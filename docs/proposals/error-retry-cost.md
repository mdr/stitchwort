# One error, re-elaborated at every level (SW-6291)

**Sections 2 to 6 describe a design that was not built as written.** The retries there are today are
listed in [`crates/elab/src/retries.rs`](../../crates/elab/src/retries.rs).

**Status:** design note, 8 December 2026 (SW-6291, an Opus paper lane,
from SW-6256's diagnosis). Nothing is built. The decisions in
[§8](#8-decisions-for-matt) are Matt's. Read against `main` at `8a63fe5d3`.
Updated the same day with stage 0's counts (SW-6293, merged as
`91fb078d1`) and probes of them (SW-6298, against `6423cc8fc`): §1.1,
the whole-body rows of §2 and §2.6-2.7, §4's notes on (b) and (f), §5's
sweep, and dated updates under D4011 and D4012.
A failure memo was built on 25 December 2026 for the arms of a failing
`match`, used only in an attempt that is undone if it fails, with every
input compared (SW-8326, `crates/elab/src/known_arms.rs`): a proof about a
handler that took 2.65 billion steps to be refused takes 232 million.

What is left of a wrong proof about a handler is measured in
[§10](#10-a-wrong-rule-about-a-handler-26-december-2026) (SW-8596, SW-8621):
the same comparison made again by several retries, about half the steps. The
other half was mostly one cause, found and mended in
[§11](#11-when-is-a-part-put-aside-compared-again-26-december-2026): arguments
that failed were compared again in the calls' unfoldings.

Three refusals that were still slow are counted in
[§12](#12-what-the-three-slow-refusals-spend-their-steps-on-26-december-2026)
(SW-8621): a retry that no metric counted elaborated a failing law about a handler twice.

How claims are marked:

- **[measured]**: from two runs of the release binary on the repro below
  (`STITCHWORT_MATCH_METRICS=1`, then `STITCHWORT_REWRITE_METRICS=1`,
  `STITCHWORT_JOBS=2`, `nice -n 19`, `check --no-cache`), or quoted from
  SW-6256's trace where said;
- **[read]**: read in the code or commit named;
- **[estimated]**: my judgement.

## In plain words

**The problem.** A single type error deep inside a proof can make checking
take minutes instead of a fraction of a second. In AoC's `searchDistinct`
(`aoc/src/Aoc/Common/Proofs/Search.sw`), one wrong `rewrite <- same then
inRest` under three `match`es, a pattern `let`, a `rewrite` and two
lambdas cost 1.76 billion evaluation steps, 145 s (SW-6256) [measured there]; here, 195 s at `nice -n 19`
[measured]. The correct proof checks in a few million steps. The error
itself is reported correctly; it is just found again, and again. The editor
suffers most: while that error is on screen, every edit to the declaration
waits minutes for its squiggle.

**Why.** Several places in the elaborator say "try it this way; if that
fails, undo and try it that way". Each is reasonable alone, and the ones
that might nest switch *themselves* off inside their own retry. But they
don't switch *each other* off, and an error deep down fails every
enclosing level, so each level's retry re-runs everything below it,
retries included. The work multiplies by 3 to 5 at each level of nesting
[measured, §1].

**The change recommended.** Remember failures. When a subexpression fails,
record the failure under a key that captures everything the result depends
on (the expression, what was expected, the context's content, the
elaboration modes); when an outer retry reaches the same subexpression in
the same situation, return the recorded error at once. Where anything
differs, the key differs and the work is redone as today, so no program's
outcome or elaborated term can change; a debug switch re-runs every hit to
prove it, as the effects memo already does (`STITCHWORT_SHADOW_MEMO`).
Before that, a measurement stage counts what each retry actually rescues
across the corpus, which decides the end state (§6).

**What it should do.** On the repro, from 1.76 billion steps to roughly
the cost of elaborating the declaration a few times over: tens of millions
of steps at most, a second or two [estimated; the first lane measures it].
Programs that check today are untouched in time apart from a hash-map probe
per memoised site while a declaration has a failure on record; there is
none in a declaration that checks.

## 1. What was measured

The repro is a scratch copy of `aoc/src/Aoc/Common` with the faulty
`rewrite`, checked with `check Aoc.Common.Proofs --only
Aoc.Common.Proofs.searchDistinct` (SW-6256's setup). Both runs report the
one expected `E-TYPE-MISMATCH` at `Search.sw:772` ("expected `x ∈
pending.remove x`, but this has type `x ∈ pending.remove chosen`") after
"over 1,000,000,000 evaluation steps" notes; 186 s and 190 s of CPU
[measured].

The metric lines each site prints, counted by source position within
`searchDistinct` [measured]:

| Site (line) | What it is | Lines printed |
|---|---|---|
| 715 | `match zero` | 15 |
| 717 (rewrite) | `match zero`'s `True` arm | 15 |
| 720 | `match ran`, inside `zero`'s `False` arm | 45 |
| 722 (rewrite) | `match ran`'s `Err` arm | 45 |
| 727 | `match picked` | 225 |
| 731 | `match none`, in `picked`'s `None` arm | 225 |
| 733, 737 (rewrites) | `match none`'s arms | 225 each |
| 747 (rewrite) | `rewrite variablesNow` in `let member`, in `picked`'s `Some` arm | 900 |
| 748 | `let (count, counted, more) :=` (a pattern `let`) | 1,125 |
| 749 (rewrite) | `rewrite searchBranches … then foldDistinct …` | 1,125 |
| 772 (rewrite) | the faulty `rewrite <- same then inRest`, two lambdas further in | 4,500 |

So the top of the body is elaborated 15 times and the faulty `rewrite`
4,500 times: ×3, ×5, ×4, ×1.25, ×4 from one level to the next.
SW-6256's trace counted failed attempts directly: 5 for `match zero`, 15
for `match ran`, 45 for the `let`s and `match picked` [measured there].

Two findings that correct the ticket's framing:

- **`unfold_path::retried` is not the multiplier here.** Across both runs,
  `match-retried` printed 0 lines and `rewrite-retried` 1, at a position
  outside `searchDistinct` [measured]. The partial-unfold retry only fires
  when the step kept a result during the failed attempt, and in this
  declaration it didn't. It can still compound in other proofs (§2.3).
- **The top-level body is elaborated 15 times**, before any nesting.
  Something above `match zero` retries too: `check_match_named` (the goal
  `….fst.Distinct` is a call of a `Prop` definition, §2.2) and `pure_first`
  (the body performs through bare-row calls, §2.1) are the candidates I can
  see [read]; the attribution needs counters (stage 0, §6). *Stage 0
  found otherwise: it is the whole-body retries, §1.1.*

### 1.1 Stage 0's counts (SW-6293)

`STITCHWORT_RETRY_METRICS` (SW-6293) counts, for each of ten retry (eight at stage 0, the two root ones of SW-6299)
sites, the fires (the first attempt failed and a second ran), the rescues
(the second succeeded) and the fails (it failed too). On the repro
[measured, SW-6293]:

- **15 body elaborations = 5 whole-body passes × 3 at the root.** The 5
  passes are the first and one per fire of the three retries that redo a
  whole body (§2.6), nested as `variables_retried(settle_retried(
  local_retries loop))`: the first pass; `local_retries` once (the loop
  admitted a local definition or helper and went round again); then
  `settle_body` (nothing settled); then `variables_body` (no variable
  plans), whose second attempt runs `settle_retried` again, the first
  pass with settling and one more without. So `local_retries` ×1,
  `settle_body` ×2, `variables_body` ×1: 1 + 4 = 5. The ×3 is
  `match_named` and `pure_first` at the body's own root (below).
- **`pure_first` fired 155 times and `match_named` 965, with 0 rescues.**
  Every second attempt failed again, as on any error that is the
  program's. `unfold_path` again didn't matter.

So the ×3 at the root and ×5 for the whole-body passes are a constant
factor of 15, fixed by the declaration, not by its depth; the growth
with depth below that (×3, ×5, ×4, ×1.25, ×4 in §1's table, divided by
the 15) is `pure_first` and `match_named` nested in each other.

**Two retries at the root, now counted, and not the cause** [measured,
SW-6299: `retries.rs` sites `cost_times` and `retype_total`, in the member
loop of a definition group in `lib.rs`]: a body that failed is checked
again while `make_wanted_cost_times` makes a time function a `M.cost`
waited for (SW-5820), and again after `retype_total` when the attempt met
a rigid divergence (a computation of a bare row `{e}` compared with a
total row while `e` may be partial, `effects.rs:1249` and `:1268`, D1215,
bounded by SW-439's rule). SW-6298 suspected the second of the ×3. Neither
fires on the repro or on the four probes below (both 0). `retype_total`
does fire, and rescue, on `viaJob` in `examples/reject/
partial-row-total-body.sw` (kept as `examples/accept/
retype-total-retried.sw`): a real retry that a few bodies pay, not the
repro's factor.

**The ×3 at the root** [measured, SW-6299]: it is `match_named` and
`pure_first` at the body's own root, ordinary retries of a node that
fails. In the repro's trace, at `Search.sw:715:3` (the body's `match
zero`), `match_named` fires once and `pure_first` once per pass: the
first attempt, the `match_named` one with the unfolded goal and the
`pure_first` run are 1 + 1 + 1 = 3 elaborations of the whole body, times
the 5 whole-body passes = 15. The same 3 shows at each level below.

**One error, `pure_first` twice** [measured, SW-6298 probes, release
binary at `6423cc8fc`, `--no-cache`]: `def a1 (xs: List Nat): List Nat :=
xs.map (x => x + True)` fires `pure_first` twice at the same position,
one after the other (the trace's indent shows neither inside the
other's second attempt), and no whole-body site fires. It is not an
infer pass then a check pass: `check` (`check.rs:7330`) has no fallback
to `infer`, and the two callers that run after a failure,
`infer_inner` (`:3154`) and `check_special` (`:8050`), are each reached
once per elaboration of the expression. The second fire is the whole
expression elaborated again, but not at the root: a backtrace at each
fire (SW-6299) shows both inside one `check_special` call. Its
`pure_first`'s plain attempt (`check_value`, `fallback_named`,
`propagate`, `infer`) reaches `infer_inner`, which runs the expression in
the empty row after the plain way failed (fire 1, fails again); the error
comes out, `pure_first` returns `Run(Some(e))`, and `check_special` runs
the same expression again (`run_after_plain`, fire 2). Neither
`cost_times` nor `retype_total` fires. Its shape decides when it
fires: the same error as a `let`'s value (`let ys := xs.map (…)`, then
`ys.length`) fires once at the value and once at the `let` (2 in all,
no doubling); as a dot call's receiver (`(xs.map (…)).length`) 4 times;
as a test's whole body 3 times, after one `late_literals`. `List.map (x
=> …) xs`, without the dot, fires none. Would the memo absorb it? Yes,
for everything under the root that the retype doesn't change: a hit
needs the same expected type and context, and the second pass at the
root has `e` total in the declaration's type, so keys that mention the
row miss and those that don't (here `x + True` against `Nat` with `x:
Nat`) hit. That needs the memo to live for the whole declaration,
across `in_body_of` calls, not only within `with_local_retries` (§4
(b)).

## 2. The retries, and what each rescues

About 190 places take an undo snapshot [read: `grep` for
`Snapshot::take` and `undo::attempt` in `crates/elab/src`], most of them
around a unification. The ones that re-elaborate a whole subexpression
after a failure are these [read]:

| Retry | Where | Fires on | Second attempt | Added by |
|---|---|---|---|---|
| plain, then run | `check::pure_first` (`check.rs:3190`), callers `check.rs:3154`, `:8012`, `effects.rs:3749` | any non-fatal error but `E-ABILITY` | the whole expression in computation mode, `effects::run_pure` | SW-408 (`e9cd3f3c1`), SW-439 exception (`99ea2fd7d`) |
| folded goal, then forced | `matching::check_match_named` (`matching.rs:489`) | any non-fatal error | the whole `match` against the unfolded goal | SW-4453 (`1223b918c`), SW-4456 |
| partial unfold on, then off | `unfold_path::retried` (`unfold_path.rs:102`): `check_match`, goal `rewrite`, `rewrite … at` as a term | a non-fatal error after the step kept a result | the whole `match`/`rewrite` with the step off everywhere inside | SW-4419, SW-4444 (`90199d6b0`) |
| lambda in place, then after the expected type | `apply_args_postponing`, `late_able` / `after_expected` (`check.rs:~5049`) | a lambda argument failing where the application's type is known | the lambda again, later | SW-427 (`4a9566954`) |
| literals as written, then last | `check::retrying` (`check.rs:4735`) | any non-fatal error in an application | the whole application with `late_literals` on | postponement stage 5 kept it ([postponement.md §2](postponement.md#2-stitchwort-today)) |
| variables first, then not | `Elaborator::variables_retried` (`lib.rs:3641`), counted as `variables_body` | a non-fatal body error after `check::propagate` made a plan | the whole body with variable propagation off; that result stands | SW-5220 (`24cec7b64`) |
| settled, then not | `Elaborator::settle_retried` (`lib.rs:3716`), counted as `settle_body` | a non-fatal body error after `settle_from_expected` gave a call type arguments | the whole body with nothing settled | SW-3282 (`d975482b7`), one retry per body since SW-3311 (`9d9c98ee3`) |
| helpers admitted, then again | `Elaborator::local_retries` (`lib.rs:3776`), counted as `local_retries` | a non-fatal body error after which a local definition, helper or test fact can be admitted | the whole body, with what was admitted final, until nothing more can be | local definitions step 5 (`5f4bb81e6`), SW-3087 test facts (`1dff2c3d0`), SW-5213 |
| cost times made, then again | the member loop of a definition group (`lib.rs:~4245`), not counted | a non-fatal body error once `make_wanted_cost_times` makes a time function | the whole body | SW-5820 (`0c3895164`) |
| as written, then total | the same loop (`lib.rs:~4257`), after `retype_total`; not counted | a non-fatal body error after a rigid divergence was noted | the whole body with its bare row total | partial stage 3 (`a018bc0cf`), D1215 |

### 2.1 `pure_first`: plain calls, then running

Since effect polymorphism stage 3 (SW-408), `List.map` and friends take a
row: `(f: a -> {e} b): List a -> {e} List b`. In a pure context an
expression that performs only through such calls is first elaborated as
ordinary calls, its row settled by unification ("the plain way"); if that
fails, or leaves a computation, it is undone and **run in the empty row as
before** ([effect-polymorphism.md](effect-polymorphism.md), "in a pure
context, plain calls first"). If both fail, the plain way's error is
reported, unless the run found an ability.

The run after a *failure* does two things [read]:

1. It is the old path, kept as a safety net: where the plain way refuses
   something the old path accepted, the program still checks. The run
   binds each call's result with a `let` and elaborates what follows
   against that, so it can succeed where the plain way failed. I found no
   example, test or commit that names a program it rescues; the stage 3
   commit says only "that, or a failure, falls back to running it in the
   empty row as before".
2. It finds the better message: a callback with abilities makes the plain
   way fail with a mismatch, and the run reports `E-ABILITY` instead
   (`examples/reject/map-effectful-callback-pure.sw`).

SW-439 found the same cost on the ability path (nested `map`s with an
effectful callback: 21.8 s at depth 18) and cut it by returning
`E-ABILITY` at once, because "that run can only fail the same way". Other
errors still retry.

Why it compounds: `may_perform` counts a `match` as performing if any
scrutinee or arm does (`effects.rs:2673`), and a `let` if its value or
rest does [read]. One `pending.filter (…)` deep in an arm makes every
enclosing `match` and `let` an expression that `pure_first` wraps. Each
level's plain attempt elaborates the level below with its own retries; on
failure the run elaborates it again, and inner pure subexpressions (lambda
bodies, proofs passed as arguments) go back through `pure_first`.

### 2.2 `check_match_named`: folded goal, then forced

A `match` checked against a call of a `Prop` definition (`Parse.Follows a
b`) keeps the call in its motive, so arm goals show it folded, and the
partial unfold sees the call it was designed around (SW-4453). "Where that
fails, the `match` is checked again against the forced `expected`, as
before, and that outcome stands, so a `match` that checks unfolded still
checks" [read]. It rescues every `match` whose arms only check against the
unfolded goal; the folded form is the newer one. It doesn't switch off
inside its own retry: each nested `match` against a `Prop` call retries
again.

### 2.3 `unfold_path::retried`: partial unfold on, then off

The partial unfold (docs/proposals/partial-unfold.md) leaves a goal partly
folded, and something later in the same `match` or `rewrite` can fail on
it where it passed on the computed goal (SW-4419). So a `match` or
`rewrite` that fails after keeping a result of the step is re-elaborated
with the step off, and "that second outcome stands"; it rescues
`examples/accept/partial-unfold-retried.sw` and any proof like it. "A
retry inside a retry has the step off already, so nesting costs at most
one extra attempt per level" [read, `unfold_path.rs:91`]: alone, that is
quadratic in the nesting depth, not exponential. Nested inside the other
retries, whose second attempts turn the step back on below them, it
multiplies like the rest.

### 2.4 Arguments, and literals

A lambda argument that fails where the application's expected type is
known is checked again after that type has been compared (SW-427); an
application that fails is elaborated again with number literals checked
last (`retrying`). The second switches itself off inside its retry
(`late_literals`). Both re-elaborate a lambda body or an application, so
both multiply the levels below them; `searchDistinct`'s error sits inside
two lambda arguments, where the counts in §1 grow ×4.

### 2.6 The whole-body retries

Three retries redo a whole definition body (a definition's, a test's, a
default's, a partial or `decreasing` body: everything through
`with_local_retries`), each once a mode that only helps most bodies has
made this one fail [read]:

- **`variables_body`** rescues a body where checking a call's variables
  first with its `_`s (SW-5220's plan) fixed an unknown in an order that
  made a call further away fail: AoC 2020 day 16's `runsRule`, kept as
  `examples/accept/variable-plan-retried-without.sw`. Its rule is "the
  plan never makes a body fail that checks without it".
- **`settle_body`** rescues a body where taking a call's type arguments
  from its expected type (SW-3282) picked ones that only match by
  unfolding (`Ph Nat 0` against `Ph Char 0`);
  `examples/accept/settle-from-expected-in-a-plan.sw` and
  `examples/goals/settle-from-expected-retried.sw` (SW-3311). Same rule:
  a body is accepted whenever it is without settling.
- **`local_retries`** is how local definitions and helpers become usable:
  a body that fails before a `def` or `theorem` line in it (or a lifted
  `match`) is admitted is elaborated again with it final, and a body that
  fails where a test fact is expected, with a proof of its reading, is
  elaborated again with the fact built (SW-3087,
  `examples/accept/build-from-reading.sw`). It rescues routinely: loading
  std with `--no-cache` for a two-line probe showed two rescues already,
  in `Std.List.isSortedByIff` and `Std.List.countZeroOfNotContains`
  [measured, SW-6298].

Nested as they are, on an error that is the program's they always run
all their passes: 5 on the repro (§1.1). They don't multiply with depth,
since each is at the body's root, but they multiply everything below
them, inner retries included, by that constant; the ×3 of §1.1 is
separate, at each node that fails.

### 2.7 The general shape

Every retry above is sound and each was added to keep a program checking.
The cost appears only on the error path, and only when retries nest: if
level *k* retries with probability one (an error below always fails it),
its work is (1 + extra attempts) × level *k*+1's, so *n* levels cost
roughly cⁿ for some c between 2 and 5. Today nothing bounds it short of
the 10-billion-step budget.

## 3. What a fix must keep

- **Acceptance and terms.** A program that checks today checks, with the
  same elaborated term (so the same hashes); one that fails, fails. The
  retry's rescues (§2.1-2.4) are exactly the programs a careless fix
  would lose.
- **Messages.** The error reported is today's, for the same reasons: the
  plain way's unless the run found `E-ABILITY`, the second outcome of an
  unfold retry, and so on.
- **The editor and `check` agree.** Whatever is remembered lives only
  within one declaration's elaboration.

## 4. The options

### (a) Don't run after a failure that can't involve a computation

Decide, from the plain way's failure, that the run can only fail the same
way, as SW-439 did for `E-ABILITY`, and skip it.

- *By error kind* (a type mismatch in a proof, a rewrite that found
  nothing): cheap, a few lines. **Can change acceptance:** the run binds
  call results with `let`s, which changes what proofs below see (the
  table in effect-polymorphism.md has a `calc` step and an `Eq.cong` that
  behaved differently with and without the `let`s), so any error kind
  downstream of a bare-row call can come out differently.
- *By what the expression or expected type mentions*: skip the run when
  no ability, computation type or bare-row call is in the expected type.
  **Can change acceptance:** the bare-row calls are inside the expression
  by construction (that is why `pure_first` was called), and the expected
  type rarely mentions them.
- *By taint*: record, during the plain attempt, whether the failing check
  read any term built from a bare-row call's result; skip the run if not.
  Sound if the tracking is complete, but it threads a flag through
  unification, evaluation and the rewrite search. Large, and its
  completeness is the kind of argument that silently goes wrong.

Risk: high for the cheap forms, cost high for the sound one. It also only
addresses `pure_first`.

### (b) Remember failures within a declaration (recommended)

A per-declaration map from a key to the error a subexpression's
elaboration failed with. On entry to a memoised site (`check` and `infer`
of a `match`, `let`, `rewrite`, lambda body or application), look the key
up; on a hit return the recorded error; on a non-fatal failure record it.

The key must name everything the outcome depends on, and when it can't,
nothing is recorded:

- the expression (its address, as `performs_memo` names expressions, with
  the same rule that only expressions known to stay allocated are
  recorded);
- the modes: whether the partial unfold is on, `late_literals`,
  `bare_rows_pure`, plain or computation mode with its row, folded or
  forced goal;
- the expected type, zonked and quoted;
- the content of the context the expression can see: each variable's type
  and, for a `let`, its value, zonked and quoted, named by position from
  the innermost so that a run's extra `let`s further out don't shift it.
  `Ctx::identity` is not enough: a retry binds afresh, which gives fresh
  identities, so it would never hit;
- no unsolved metavariable anywhere in the above: a failure that depends
  on how an outer unknown will be solved is not recorded.

What a skipped elaboration would have done besides failing must be
replayed: `unfold_path`'s `KEPT` counter (an outer `retried` decides by
it), `kept_matches`, `queue::note_retried`, the error frames. The entry
stores the counters' increments and the hit applies them. A failure during
which a postponed check from outside the expression was woken is not
recorded (its outcome depends on that check).

The memo must outlive the retry's undo, which is the point:
`performs_memo` empties itself when the metavariable store takes anything
back (`meta_epoch`), which every retry does. Failures with ground keys
don't need that rule, since they read no metavariable.

**The whole-body passes (added after stage 0).** The memo covers them
only if it lives for the whole declaration: across `local_retries`'
`clear_metas`, across `settle_retried` and `variables_retried`, and
across the root's `in_body_of` calls (§1.1), not inside any of them. The
key then needs the whole-body modes too: variable propagation on or off,
settling on or off, which local definitions and helpers are admitted
(`preadmitted`), and the declaration's type after `retype_total`. Put in
the key as they are, they differ in every pass, so each of the 15 passes
misses at every level: the memo still bounds each pass's nesting, but
the error costs 15 bounded passes. To hit across passes, an entry
records instead which of those modes its failure *read*: whether it
settled a call (`decl.settled` grew), made a variable plan
(`variable_plans` grew), or referred to a local helper; a failure that
read none of them is keyed without them. That is the same "record what
it depends on" rule as the rest of the key, and the shadow mode checks
it the same way. Most of the repro's work is then one pass plus a hit
per pass [estimated]. What `local_retries` admitted is the one mode a
failure can depend on without reading a flag (a helper's body became
visible), so a failure that mentions a helper keeps the admitted set in
its key.

- **Can it change acceptance?** Only through a false hit: a key equal
  where some input the key misses differs. A miss only costs time.
  `STITCHWORT_SHADOW_RETRY=1` (like `STITCHWORT_SHADOW_MEMO`) re-elaborates
  every hit and panics if the outcome differs, run by Overmind over the
  corpus before the switch is trusted.
- **Cost:** an Opus lane, the key and the replay being the hard part;
  about 2 to 3 hours of agent time, plus the shadow sweep on Overmind
  [estimated, from SW-4889's memo].
- **Risk:** medium, contained by the shadow mode. The saving is uncertain
  until measured: if the inputs at the innermost failure differ between
  attempts (a run's `let`s make a match's equation read differently, an
  unfold retry changes an arm's goal), those levels miss. On the repro the
  error's expected type (`x ∈ pending.remove chosen`) and the context it
  reads look the same in every attempt [read], so most levels should hit.
  The lane measures the hit rate first.
- **What it bounds:** each level's retry still re-elaborates the
  subexpressions that *succeed* before the failure point, but stops at the
  failure: the work becomes roughly levels × size instead of cⁿ
  [estimated].

### (c) Mark inner failures as final

When a level has tried both ways and both failed, mark its error as final,
and let outer retries that reach it fail at once, without a key.

- **Can change acceptance:** yes. An outer retry changes the inner level's
  inputs: the partial unfold off changes the arms' goals (that is how
  SW-4444 rescues anything), a run adds `let`s the inner proof sees, a
  forced goal changes the motive. "Both ways failed here" doesn't mean
  "both ways fail under every outer choice". Made sound, it needs the
  comparison of inputs that is (b).
- **Cost:** small (an error flag, checked by each retry). **Risk:** high,
  and silent: a lost rescue looks like an ordinary error in the user's
  program.

### (d) A diagnostic only

Count re-elaborations per declaration and say so: the "still checking"
note gains "… re-elaborating after an error at Search.sw:772 (4,500
times)". The editor could also show the first error found as provisional
while the retries run, since it is almost always the one reported.

- **Can change acceptance:** no. **Cost:** a Sonnet lane, under an hour.
  **Risk:** low. It fixes nothing, but tells the user where to look, and
  it is worth having beside (b).

### (e) A cap on retries per declaration

After *N* failed retries in a declaration, retries stop and the first
error stands. **Can change acceptance:** yes, for a program needing more
than *N* retries to check; stage 0's counts would set *N* with margin.
Cheap. A backstop for what (b) misses, not a fix.

### (f) One switch for every retry

Generalise `unfold_path`'s rule: inside any retry's second attempt, no
retry fires. Bounds the work to linear in the depth. **Can change
acceptance:** yes, for a program that needs two different rescues at two
levels (a forced goal outside and a run inside). Stage 0 can count those.
Cheap.

Applied to the whole-body passes (§2.6), (f) would switch off
`pure_first`, `match_named` and the rest inside passes 2 to 5, and it
could not switch off `local_retries`, whose next pass is how a local
helper becomes usable at all: a body needing a helper admitted *and* a
forced goal or a run inside would be refused. So (f) cuts the inner work
of the later passes but not the number of passes, and its acceptance
risk grows with them. It doesn't change the recommendation.

### Side by side

| Option | Acceptance can change | Cost | Fixes the repro |
|---|---|---|---|
| (a) by kind / mention | yes | small | `pure_first`'s part only |
| (a) by taint | no, if complete | large | `pure_first`'s part only |
| (b) failure memo | no, barring a false hit, which the shadow mode checks | medium | yes, as far as keys hit |
| (c) final marks | yes | small | yes |
| (d) diagnostic | no | small | no |
| (e) cap | above *N* | small | yes, at *N* |
| (f) one switch | for nested rescues | small | yes |

## 5. Recommendation

(b), with (d) beside it, after a measurement stage:

- **Stage 0 (Sonnet, about an hour, then Overmind).** Counters, printed
  under a metrics switch, for each retry in §2: fired, rescued (second
  attempt succeeded), and failed again; for `pure_first`, also "plain
  failed, run failed with `E-ABILITY`" (a message only the run finds).
  Then on the repro, to attribute its ×3 to ×5 per level, and across std,
  examples, AoC, the roguelike and `tools/fmt` on Overmind (a broad run,
  so not in the lane). This says what each retry is worth and settles
  D4012.
- **Stage 1 (Opus).** The failure memo with its shadow mode, and (d)'s
  note.
- **Stage 2, depending on stage 0.** For each retry that rescues nothing
  in the corpus, or whose rescues can be made to check on the first path,
  remove it (D4012).

I don't recommend (a), (c), (e) or (f) as the fix: each trades a silent
change in what checks for speed on a path that only errors take, and (b)
gets the speed without that trade.

**After stage 0 (8 Dec 2026).** The counters are in (SW-6293) and
attribute the repro: §1.1. The recommendation stands, with three
additions:

- Stage 1's memo is per declaration, outliving every whole-body pass
  and the root's retries, with the whole-body modes in its key only
  where a failure read them (§4 (b)). Its first measurement is the hit
  rate across passes 2 to 15, not only within one.
- The two root retries of §1.1 (cost times, `retype_total`) are counted
  as `retries.rs` sites (SW-6299); they are not the ×3.
- Stage 2's candidates now include the whole-body retries. One of them,
  `local_retries`, is not a fallback but how helpers become usable, and
  already rescues in std, so it stays whatever the sweep says. For
  `variables_body` and `settle_body` the sweep may show the four
  combinations they try (propagation and settling each on and off) need
  not all be tried: going straight from both on to both off is two
  passes instead of four, but refuses a body that checks only with one of
  them on, so it is a D4012 question for whichever combination rescues
  nothing.

#### The corpus sweep (stage 0's evidence)

`check --no-cache` prints a `retries NAME: …` line for every declaration
that retried, and a `retries total:` line [read, `docs/workflow.md`]. A
sweep keeps the lines with a rescue:

```sh
# in each of aoc/, games/rogue/, tools/fmt/
STITCHWORT_RETRY_METRICS=1 STITCHWORT_JOBS=2 nice -n 19 \
  stitchwort check --no-cache 2>&1 | grep '^retries ' > retries-$(basename $PWD).log
grep 'rescues=[1-9]' retries-*.log

# std on its own, from the repository root
STITCHWORT_RETRY_METRICS=1 nice -n 19 stitchwort check --std --no-cache \
  --std-dir crates/elab/src/std <each top-level folder or file of the library> \
  2>&1 | grep '^retries ' > retries-std.log

# the examples, one file each (they aren't a project)
ls examples/accept/*.sw examples/goals/*.sw | xargs -I{} sh -c \
  'STITCHWORT_RETRY_METRICS=1 nice -n 19 stitchwort check --no-cache {} 2>&1 | grep "^retries "' \
  > retries-examples.log
```

Two things to read the logs by. With `--no-cache`, every project run
also elaborates the std files it loads, so std's declarations
(`retries Std.…`) appear once per run: count them from
`retries-std.log` and drop them from the others. And a fire only says a
retry ran; the evidence for D4012 is a site's rescues, by declaration,
with the second attempt's success standing for a program the retry
keeps.

Where: it is a broad run (whole AoC, the roguelike, `tools/fmt`, all of
std and the examples, uncached), so it is Overmind's, or Speedwell's in
compute mode, one heavy job at a time; never a lane's. A lane that wants
a sample runs it on the one namespace it is working on.

## 6. The end state

One way to elaborate each construct where possible, and retries only
where a second way is still needed: the plain way for pure code, with the
run reserved for an expression whose plain type is a computation; each
remaining retry with a test naming a program it rescues. Behind them, the
failure memo, so that no nesting of the retries that remain can multiply
the error path's work. An error then costs about what checking the
declaration costs, and the editor shows it as fast as it shows success.

## 7. How a lane would test it

- **Rescues still rescue**, by name: `examples/accept/partial-unfold-retried.sw`
  (the unfold retry), `examples/accept/handlers-pure-context.sw`,
  `examples/accept/effect-rows-uses.sw` (`pure_first`), and the `match`
  against `Prop` calls in the `Parse.Follows` proofs that SW-4453 moved
  (check the one `tools/fmt` namespace they live in). For the whole-body
  passes: `examples/accept/variable-plan-retried-without.sw`,
  `examples/accept/settle-from-expected-in-a-plan.sw`,
  `examples/goals/settle-from-expected-retried.sw`,
  `examples/accept/build-from-reading.sw` and
  `examples/accept/proof-through-local-def-match.sw`.
- **Messages unchanged**: `examples/reject/map-effectful-callback-pure.sw`,
  `examples/reject/map-callback-effectful-later.sw`,
  `examples/reject/row-defaulted.sw`, and the reject snapshots of any
  example whose expected error comes from inside a nested `match`.
- **Terms unchanged**: the `hash_stability` snapshots, which a false hit
  that changed a term would move (the verifier runs them).
- **The bound**: a new test in `crates/driver/tests/resources.rs` beside
  `nested_maps_check_in_work_polynomial_in_their_depth` (SW-439's): a
  `match` nest of depth 5, 10 and 15 over a bare-row call with a type
  error at the bottom, asserting that the work from 10 to 15 grows no
  more than from 5 to 10 (linear-ish), where today it grows by about 3⁵.
  It fails before the memo and passes after.
- **The repro**: steps and time for `searchDistinct` before and after,
  recorded in the performance log; target under 50 million steps
  [estimated].
- **The shadow sweep**: `STITCHWORT_SHADOW_RETRY=1` over std, examples
  and AoC, on Overmind, before the lane is called done.

## 8. Decisions for Matt

- **D4011: Fix the error-path slowdown with a memo of failures (option
  b), which keeps every program's outcome, message and elaborated term
  unchanged, checked by a shadow mode over the corpus, after a stage that
  counts what each retry rescues? [rec: yes]** It removes the
  multiplication without changing what checks; the other cheap options
  each change what checks in principle.

  *Update, 8 December 2026 (SW-6298):* the recommendation is unchanged.
  Stage 0 (§1.1) found that the repro's 15 body elaborations come from
  whole-body retries (5 passes) and the declaration's root (×3), not from
  the per-expression retries this question had in view. The memo covers
  them only if it lives for the whole declaration and keys the
  whole-body modes by what a failure read (§4 (b)); that is part of
  what "option b" means here, not an extra decision.
- **D4012: If stage 0 finds that a retry rescues no program in std,
  examples, AoC, the roguelike and `tools/fmt` (for `pure_first`: running
  an expression after the plain way failed), may a later lane remove it,
  so that a program only that retry would rescue is refused with today's
  error? Each rescue stage 0 does find would first be made to check
  without the retry. [rec: yes]** That is the end state of §6: fewer ways
  to elaborate the same code, each one tested. It changes what checks
  only for programs not in the corpus, which is why it is yours.

  *Update, 8 December 2026 (SW-6298):* the recommendation is unchanged.
  The retries stage 0 counts now include the three whole-body ones
  (§2.6). `local_retries` already rescues in std, so it is never a
  candidate; the others, and each combination of `variables_body` and
  `settle_body`, are, by the same rule. On the repro, `pure_first` and
  `match_named` rescued nothing in 155 and 965 fires, but that is one
  failing declaration; the corpus sweep of §5 is the evidence.
- **D4013: Add a per-declaration cap on retries (option e) as a backstop,
  so that a program needing more retries than the cap fails? [rec: no]**
  Revisit only if the memo's hit rate turns out poor on real errors.

## 9. Findings worth tickets

- The top-level body of `searchDistinct` is elaborated 15 times on the
  error path before any nesting [measured]; which retries do it is
  stage 0's first question. *Answered by SW-6293: 5 whole-body passes ×
  3 at the root (§1.1).*
- Count the two root retries (`make_wanted_cost_times`' loop and the
  check again after `retype_total`, `lib.rs` around 4245 and 4257) as
  `retries.rs` sites, and confirm that they are the ×3 on the repro and
  the second `pure_first` fire on `xs.map (x => x + True)` (§1.1). A
  Sonnet ticket, before the sweep.
- Run the corpus sweep of §5 on Overmind (or Speedwell in compute
  mode), and file each rescue found by site and declaration.
- SW-6256's attribution to `unfold_path::retried` doesn't hold for this
  repro: it fired 0 times inside `searchDistinct` [measured]. The ticket
  title of SW-6291 names it; the fix is the same either way.

## 10. A wrong rule about a handler (26 December 2026)

SW-8596 and SW-8621, measured on `lane/SW-8601`, before §11's change. Nothing
is built from this section; §4 (b)'s memo is the design it bears on.

`examples/reject/handler-rule-false.sw` has two tests before its write. With
one, two and three tests its refusal takes 14.6, 216 and 582 million steps
[measured]. A service with three tests and a transaction (the ninth trial's
planted fault in `paidKeeps`) has no verdict after 1,000 million steps and
seven minutes; the same trial's fault in `settledByKeeps` is refused after 326
million, and one in a query after 54 million [measured].

**What the steps go on.** Nearly all are in a few outermost comparisons, the
type of a law against the type expected, which differ only deep in the handler
as it runs under its abilities:

| tests | steps in all | in comparisons over 300,000 steps | how many | counting equal ones once |
|---|---|---|---|---|
| 2 | 216 M | 193 M | 20 | 137 M |
| 3 | 582 M | 545 M | 46 | 282 M |

Two comparisons count as equal here if both sides are the same with fresh
unknowns numbered from 0, at the same level, with the same switches on (solving
from arguments, abstracting, reading arguments). The dearest is made three
times over at 37 million steps each, and twice more with abstraction on. The
retries that repeat them are `lambda_late` (62 fires, 28 of them rescues, with
three tests), `propagate_failed` (18), `unfold_path` (16) and `lambdas_held`
(6). `rows_known` fired in none of the programs above.

**So a memo of failed comparisons would halve this, not mend it**: 282 million
steps with three tests is still over ten seconds, and the count grows with each
test. It would also have to be right about more than the two sides. Each of
these failures leaves six to nine unknowns solved, which its caller may undo or
build on, so a hit has to leave the same behind or be confined to callers that
undo; and the key must hold what the comparison reads beside its sides: the
types of the unknowns, which of them are frozen or pending, and the postponed
constraints. SW-8584's review found a true theorem refused because one switch
was missing from the key of a smaller memo.

**Inside one comparison** (34.6 million steps with two tests):

- It compares 196,000 pairs, but only some 1,500 are pairs of calls the memo of
  calls (`CallMemo`) can file, 808 of them distinct. The rest are handlers that
  are stuck, and the ability rows in them.
- The same part of the handler is compared about 16 times: at each `let` once
  by the arguments and once in the unfolding, and each time once before an
  unknown beside it is solved and once after, since a part put aside is compared
  afresh when anything was solved, though not what it waits for.
- Three ways of finding more pairs again were tried and gave little: a state
  known again when the same solutions are made after an undo (no change);
  stuck handlers filed as calls are (206 million for the whole program, from
  216); those and the level left out of the key (196 million).
- A sample of the running checker is flat: hashing shapes 16%, reading values
  back 15%, forcing 9%, evaluating a part put aside again 6%.

**What to look at next**, in this order: whether a part put aside need be
compared again when no unknown it is stuck on has been solved, which would take
much of the doubling at each level away [estimated]; then the memo across
retries, for callers that undo. (§11 measured the first: it would save 5% at
most. The doubling had another cause.)

## 11. When is a part put aside compared again? (26 December 2026)

SW-8596, on `lane/SW-8596`: the first idea at the end of §10, designed on paper
before anything was built.

**What happens today** [read: `values_differ`, `other_task` in
`crates/elab/src/unify/run.rs`]. A pair that differs while a side is stuck on
an unknown is put aside at the bottom of its run (`Task::Later`), with the
length of the solution trail at that moment. When the rest of the run is done:

- the trail is no longer than it was: the pair differs for good;
- it is longer: both sides are read back and evaluated afresh, and compared
  from the start. *Any* solution counts, of any unknown.

If the pair is still stuck it is put aside again, with the new length. Runs
nest (a call's arguments are a run of their own), so a pair inside a pair put
aside is compared again by its own run, each time its outer one is.

**The idea.** Compare it again only if an unknown it is stuck on has been
solved. "Stuck on" can't mean the unknown at the head that `blocked` finds: a
comparison also fails on a second unknown, on one that an unfolding meets three
calls down, or on what the *type* of an unknown says (whether it is a proof).
The rule that changes no answer is about everything the comparison could have
read. A comparison is a function of:

1. its two sides, as evaluated;
2. the solutions of the unknowns they mention;
3. the types of those unknowns and of the context's variables (proof marks,
   `is_proof`; `solve`'s and `by_instance`'s look at an unknown's type), and
   the unknowns in *those*;
4. the switches in force (`Rules`, the pending and awaited unknowns), the row
   constraints put aside and the fallbacks given;
5. the steps left.

So a pair may be left alone only when all of this holds:

- (a) its last comparison began from sides that read back to the same terms as
  now. This covers 1 and 2, since reading back puts every solution in. The
  sides must have been *evaluated from* those terms: a side as it first came
  may hold an old solution deeper than `stale` looks, and evaluating it afresh
  is itself what lets it compute;
- (b) that comparison solved nothing, put no row constraint aside and gave no
  fallback. A failed comparison keeps what it solved, so one that solved
  something starts from another state the second time;
- (c) nothing solved since is mentioned in the types of 3;
- (d) it is the same run, so the switches are the same. A pair is only ever
  compared again by the run that put it aside.

**What could go wrong with less than that:**

- *More than one unknown.* `f ?a ?b` stuck on `?a`, then on `?b`: remembering
  the first alone leaves it aside when `?b` is solved. (a) counts them all.
- *Unlocked deeper in.* `?a := g ?c`, and later `?c` solved: the pair doesn't
  mention `?c` as written. Reading back follows solutions, so (a) sees it.
- *Another budget.* `within_read_steps` answers "no" when its own small
  allowance runs out, which doesn't depend on what is left outside, so it
  repeats. Running out outside is an error, never "different".
- *Another mode of unfolding.* A definition opened or sealed moves
  `meta_epoch` and can't happen inside a run.
- *An attempt undone.* The record lives in the task on the run's own work
  list, not in a table: when the run ends, or its caller undoes it, the record
  is gone. A trail cut back and grown again to the same length can't fool a
  comparison of terms, as it can a comparison of lengths.

**The alternatives, on paper.**

| Way | For | Against |
|---|---|---|
| Watch only the unknown that `blocked` found | nothing to read back | refuses what is accepted today: see the first two cases above |
| Log every unknown read unsolved during the comparison | exact, cheap | a call's kept unfolding was made by an earlier comparison and reads nothing the second time, so the log misses it; it would need a log per kept unfolding |
| **The terms, as (a) to (d)** | local to the task; no table to undo | a read-back per pair put aside, and no gain where the comparison itself solved something |
| Compare only the failing parts again (`known_late` across a solution) | goes on from the difference, not from the top | the parts were made with the old solutions; the ones that unified may need it too |
| §4 (b)'s memo across retries | reaches the other half | §10: more state in its key, half the steps at best |

**What decides it** is how often (a) to (c) hold where the steps go, which can
be counted without building any of it.

**Counted: not worth building** [measured]. Steps spent comparing parts again
that (a) to (d) would have left alone:

| program | steps in all | could be left alone | the same, but had solved something |
|---|---|---|---|
| one test | 14.6 M | 0.003 M | |
| two | 216 M | 10.8 M | 1.1 M |
| three | 582 M | 30.9 M | 3.2 M |

**Where the doubling comes from** [measured, from the tree of one comparison of
34.6 million steps]. `same_arguments` compares two calls argument by argument.
If one fails, it takes back what was solved, and the calls are compared by
their unfoldings, which hold the same arguments. So the failed argument is
compared again from the *same* state, and inside it the same happens one level
down. One pair of `Sql.Stepping.closing` cost 2.3 million steps, 14 times over.
The records of pairs that failed (`CallMemo`) skipped none of these, since each
had solved something before it failed, and those records are only for pairs that
solved nothing.

**What is built** ("The last pair of a run" in `run.rs`). A pair met when
nothing else is left on its run's list is compared as if in a run of its own.
If the run fails, that pair is recorded as failing from the state it was met in.
The record is used only by `same_arguments`, which takes back whatever was
solved, and only for a pair that is again the last of its run.

**Why no answer changes:**

- The comparison of one pair alone depends on the pair, its level, the
  solutions, the row constraints put aside, the fallbacks given and the
  switches. All of these are compared or in the key, but for the switches that
  can't change while the record lives, which is one outermost comparison.
- What it had solved doesn't matter, as the one caller undoes it. What an undo
  doesn't take back (a constraint put aside, a fallback) keeps a pair out of
  the record.
- A pair with others beside it is neither recorded nor looked up: another part
  could solve what it waits for.
- A call keeps its unfolding, and one kept since before the latest solution can
  be stuck where a new one computes. So the record is made and used only while
  nothing has been solved since solutions were last taken back
  (`MetaStore::epoch_adds_nothing`).
- Running out of steps is an error, and never recorded.

As a check, a compiler that made every skipped comparison after all, without any
record, was run over the programs below, with a lower threshold for recording: 4,311
skipped comparisons, 107 of them outside the wrong proofs, and every one failed
again [measured].

Steps, with the same errors shown [measured]:

| program | before | after |
|---|---|---|
| one test | 14.64 M | 14.64 M |
| two (`handler-rule-false.sw`) | 216.3 M | 82.0 M |
| three | 582.1 M | 198.5 M |
| the trial's `settledByKeeps` | 325.4 M | 304.8 M |
| the trial's `paidKeeps`, as it should be | 53.7 M | 52.5 M |
| the guide's bakery with a wrong write, `toldSteps` | 312.9 M | 312.9 M |
| `Std.Sql.WorkerSteps.bindFrom`, which succeeds | 30.65 M | 30.65 M |

Only a comparison of 20,000 steps or more is recorded. With 1,000, filing pairs
that were never met again cost the bakery's other law 7%.

**What is left.** With two tests, the largest comparisons are still made four
times or so each by the retries: §10's other half, whose memo has to hold for
callers that build on what a failure solved. A fault under a transaction gains
little, and `paidKeeps` still has no verdict in seven minutes. The guide's
bakery has another cause: no comparison in its `toldSteps` takes over 300,000
steps, and the steps go to `pure_first` (62 fires, all failing), `lambda_late`
(37, all rescues) and what they elaborate again.

## 12. What the three slow refusals spend their steps on (26 December 2026)

SW-8621, on `lane/SW-8621`: counted before anything was changed. Each proof was
checked alone, and each lambda's check noted with what it was asked: its goal and
the types in scope, by their terms, the unknowns in them numbered afresh, and the
rules in force.

| proof | steps | what they go to |
|---|---|---|
| the bakery's `toldSteps` | 313 M | 17 tries of one `cases … then`, 11 to 21 M each. `pure_first` and `lambda_late`, which fire most, cost under 1 M each |
| `settledByKeeps` | 344 M | one lambda (231:30) checked 32 times, half of them where it stands and half once its goal is known, each half with the *same* goal every time |
| `paidKeeps` | none after 170 s | the same, with more laws nested |

[measured]

**Which retries ask for `settledByKeeps`' 32.** The product of four, each
doubling: `variables_body`, `settle_body`, `lambdas_held`, and
`holes_by_arguments`, which `STITCHWORT_RETRY_METRICS` doesn't count. The right
proof of `paidKeeps` takes 52.5 M (§11), so it is refusing that is dear.

**The bakery** is another matter: four rounds of tries (the partial unfold on and
off, `checked_further`'s two checks) over a goal that is false. The rounds differ in
what the tries may do, and each repeat is a little under half. Nothing here saves
half on its own.

**The ideas:**

| idea | `settledByKeeps` | `paidKeeps` | |
|---|---|---|---|
| remember a lambda that failed in a check to be undone, as `known_arms.rs` does a `match`'s arms | 292 M [measured, by a throwaway build] | 4,646 M, 369 s: a verdict [the same] | under half; and its key would have to compare all that is known of each unknown |
| the same across attempts at a body | 145 M [estimated] | | the attempts' rules differ, so it could refuse what is accepted |
| no `lambdas_held` after a trial that fails again | 340 M [estimated] | | the trials are the cost |
| **no `holes_by_arguments` where it is the first attempt over again** | 161 M: 183 M are inside it [counted] | 752 M of the first 170 s are inside it [counted] | over half, and it can be proved |

**`holes_by_arguments`** elaborates a failed call with a `_` again, and compares
each later argument with its parameter's type by the arguments of the two calls,
to learn what the `_` is. It is meant to run only where an argument could say so
(`written_later_mentions_it`). But a lambda counts as such an argument, and
lambdas are never compared that way: `by_arguments_first` is asked by
`explicit_arg`, and a lambda goes to `lambda_arg`. A handler's law that names its
test is just that shape: `testing (sum > most) _ _ (_ => before) (_ => …)`. With `_`
for the test too, the goal is propagated first and none of this happens.

**When the second attempt must fail as the first did.** It differs from the first
in three things only [read: every use of `Decl::holes_by_arguments`,
`fallback_with_holes`]. So it is left out when none of them can matter:

1. *It doesn't propagate the expected type first.* The first attempt mustn't have
   either: `propagate` must have answered `None`, which changes nothing.
2. *It compares arguments by the two calls' arguments first.* No argument the
   first attempt reached may have been one it would do that for: not a lambda, not
   a `_`, and with an unknown in its parameter's type.
3. *No such retry is made inside it, and none is put off.* None inside the first
   attempt may have succeeded. One that failed was undone, so without it the
   first attempt goes the same way.

Then the second attempt does what the first did, from the same state, and fails.
Its error is thrown away today in any case. What it leaves behind is what the first
left, which is undone as before. A search inside a later `rewrite` may take steps
in proportion to those already taken, so the steps left out are counted there as if
they had been taken (`known_arms::steps`): no limit gets smaller.

One thing more: a failure inside that the first attempt puts off passes on its error
as it was, where the second may word it better (`check/written_argument.rs`). That
only turns one `E-TYPE-MISMATCH` into another, and what is done next goes by an
error's code and kind, not its words.

**What is built**: just that (`fallback_with_holes` in `check/compare.rs`), and
`STITCHWORT_RETRY_METRICS` counts the retry. Steps, with the same errors shown
[measured]:

| program | before | after |
|---|---|---|
| `settledByKeeps` | 343.5 M | 138.6 M |
| `paidKeeps` | no verdict in 170 s | no verdict in 420 s, over 4,000 M |
| the bakery's `toldSteps` | 313.4 M | 313.4 M |
| a wrong rule after one, two, three tests (`handler-rule-false.sw`) | 15.4, 83.5, 200.9 M | 14.5, 82.6, 200.1 M |
| three laws around a false claim, no database (the test) | 7.6 M | 4.9 M |

As a check, a compiler that made every attempt left out after all was run on
`settledByKeeps` and on the library: 12 of them, and every one failed again with
the message of the first. The library has none; its hashes are the same.

**What is left.** `paidKeeps` is still refused by nothing but patience.
`lambdas_held` tries each lambda in place and, when that fails, again once its goal
is known, and both hold the next lambda in, tried twice in the same way: the steps
double with each law. The memo above ends it, at 4,646 M steps, but by itself that is
six minutes. A small program has the same trouble: `examples/accept/lambda-laws-nested.sw`
with its last arm answered by `kept` and one of its three steps left out has no
verdict in 60 s.

## 13. A wrong proof of one route (27 December 2026)

`Http.Routes.everyHandler` takes a tuple with a proof for each route of a service. A wrong
one took 30 to 95 s in a trial (SW-8739), and the error was at the first route, whose
proof was right. Two causes, both mended (SW-8749):

- **A tuple compared with a stuck call.** Where the routes are `_`, the type of the
  proofs, `List.All … ?routes`, is stuck until they are known. That counted as a pair
  that comparing might settle, so after a failure `holes_by_arguments` elaborated the
  call once more. A tuple gives such a type nothing: it is left out
  (`tuple_against_stuck` in `check/apply.rs`).
- **The first attempt over again.** The first attempt at these theorems fails at the
  first route whatever the proofs are, because the handlers' row isn't known yet, and
  `rows_known` then has the body checked with the row. When that failed too, the first
  attempt was run again for its error. Now a failure further on in the file than the
  first one is the one reported (`further_on` in `lib.rs`).

The trial's six routes, in M steps, with the routes as `_` and written out [measured]:

| the proofs | before, `_` | after, `_` | before, written out | after, written out |
|---|---|---|---|---|
| all right | 46.4 | 34.5 | 225.7 | 238.4 |
| route 4 has another handler's proof | 223.5 | 99.8 | 575.3 | 382.1 |
| route 3 without `mapAnswer` | 116.9 | 47.4 | 469.2 | 278.3 |
| route 3 without `noCallsOrClock` | 88.1 | 33.0 | 431.4 | 238.0 |
| route 1 with the wrong hypothesis | 32.0 | 16.1 | 16.7 | 16.7 |

Route 4's costs twice what the right proofs do: its proof is a function of a pattern,
which `match_named` elaborates twice, and `settle_body` checks the whole body again.

**What is left.** Written out, the list costs five times what `_` does, right or wrong.
The first attempt, with the open row, compares the first route's handler with its proof
by unfolding both: about 5 s each time, and it happens four times (`propagate_failed`'s
argument and the plain one, in each of `settle_body`'s two passes). None can succeed
before the row is known; with the row, the whole body takes 1.4 s. Trying `rows_known`
before `settle_body` when the failure is under an open row would save half [estimated].
Until then, `_` for the routes is the quicker way to write it.

## 14. A second check for a name that was a plain value (27 December 2026)

SW-8766. The mistake in `failed_arm_cost/handler.sw` added 14 M steps after SW-8326. It
added 17 M with batch 71's compiler, and 60 to 62 M with those of batches 78, 80, 85 and 87
[measured]. SW-8527 (batch 75) brought it: a call the effects pre-pass can't judge is taken
to perform nothing in a declaration's first check, and if that fails there is a second,
which tries each `match` as plain code and then runs it.

Here nothing had to be judged. The proof matches `(holdById id).first.means way theatre`
with `Some hold`, and `means` is a field of `Sql.Reading db out`, declared to give an `out`.
The pre-pass read that `out`, not the `Option Hold` it stands for, so `hold` might have been
a computation. Any use of the name then asked for the second check, 45 M of the 62 M steps.
Any failing proof with an arm under such a call paid the same.

**What is built** (`bound_names.rs`, "A name of an arm that is a plain value"): where an arm
binds a name whose type isn't known, the type matched is read again with the parameters
that the receivers' types tell. It is used only to say *no*: a name of a data type known in
full, with no computation in it, performs nothing alone; nor do the halves of a proof of
`p ∧ q`. A name found to be a computation, or a function, is judged as before.

| `droppedKeeps`, M steps | before | after |
|---|---|---|
| right | 1.772 | 1.773 |
| with the mistake | 63.6 | 18.8 |

[measured] SW-8725's marks for errors that no run avoids don't help here: they are for data
arguments, and this error is a proof's.

**What is left.** A method of such a name (`hold.id.max 1`) still can't be judged, since the
type is kept only for the *no* above.

## 15. Known rows first (27 December 2026)

SW-8766, the end of §13: the routes of a service written out, not found with `_`. The body
fails while its handlers' row is unknown, whatever the proofs are, and `rows_known` then
checks it with the row. Before that, `settle_body` checked it once more with the row still
unknown, and where the row's abilities came out of order, `row_order` checked it twice more
in each of those two passes: up to six passes that couldn't succeed.

**What is built.** If the body failed with a computation moved between rows partly unknown,
`settle_retried` and `rows_in_order` leave their further ways for later, and `rows_known`
tries first (`state::SettleOff`, `lib.rs`). If that checks, it is the answer. If not, the
ways left are made after all, and it goes on as it did before, so nothing is refused that
was accepted. A failure with the rows known is kept meanwhile (`FailedEarly`), so that a
wrong proof doesn't pay for that pass twice.

A body that both ways could save now has the term of the known rows. The terms of the
programs below kept their sizes.

Steps of `everyRequest`, in M [measured]:

| program | before | after |
|---|---|---|
| the trial's four routes, written out | 238.4 | 124.5 |
| the same, with `_` | 34.5 | 29.3 |
| the same, written out, route 4 with another handler's proof | 382.1 | 381.7 |
| `http-endpoint-rule.sw`, its three routes written out | 658.9 | 102.6 |
| the same, with `_`, as it stands | 21.3 | 15.3 |

**What is left.** Written out still costs four to seven times what `_` does. The one pass
with the row unknown compares the handlers twice, for `propagate_failed`'s argument and the
plain one, about 12 s each for the trial's under load. A wrong proof pays for all the ways,
as before.

## 16. The second pass over nested lambdas (27 December 2026)

SW-8740, on `lane/SW-8740`: the doubling that §12 left. Nothing is built: the change that
ends it refuses something accepted today: one example, written for it. That is a decision.

**The programs.** *n laws* is `examples/accept/lambda-laws-nested.sw` with *n* tests, and a law
pair (`totalling`, `testing`) for each, its last arm answered by `kept` instead of `keeps after
saved`. That one mistake is enough. `paidKeeps` is the eighth trial's
(`docs/reviews/eighth-database-trial/app`), with `paid` testing `before` where it should test
`after`.

**What is repeated.** `waiting_for_the_outermost` (`check/compare.rs`) elaborates an
application with nested lambdas at most twice:

- *First pass.* A lambda that fails where it stands, inside another tried so, fails that one at
  once. The outermost is then checked again with its goal known, and so on inwards: a few checks
  for each level. It ends at the user's mistake, with every goal known.
- *Second pass* (the retry `lambdas_held`). If the first failed after putting a lambda off, the
  whole application is elaborated again with each lambda tried where it stands and, when that
  fails, checked again after its own application's type is compared with its goal. Both hold the
  next law, tried in the same two ways: this is what doubles.

`holes_by_arguments` and `settle_body` then each repeat both passes, and in `settle_body` one
trial costs about five times as much.

**What the second pass is for.** It differs from the first only if a lambda that the first put
off succeeds where it stands because one inside it was held. That can tell the application
something its expected type doesn't. It was kept in SW-8584 so that nothing accepted before
would be refused.

**It is needed by one program we have** [measured, `STITCHWORT_RETRY_METRICS`]:
`examples/accept/lambda-held-for-a-later-lambda.sw`, which SW-8584 wrote for it (found by
Overmind on 27 December; the lane's count had missed it). There `lambdas_held` fires once and
rescues. With the inner call's implicit named, `step [c := True]`, the example checks and the
retry doesn't fire. An annotation on the outer lambda, `law [b := True]` or `(s: (Nat, Nat)) =>`,
doesn't do that: the first isn't enough, and with the second the retry still fires. The retry
didn't run once in the library (all 356 files) or in 295 other programs of `examples/accept`, the
guide and `docs/reviews` (those with a proof and a lambda over several lines), and the eighth
trial's `Billing.Proofs` checks without it.

**Idea 1: leave out a check that has learned nothing.** Inside a lambda's trial the goal is all
unknowns, so comparing an inner law's type with it only gives its unknowns other names, and the
held check asks what the trial just asked. A throwaway build left that check out where the
lambda's type was the same but for the names of its unknowns, none of them in the context, and
the trial had put off no argument. Two things are wrong with it:

- *It isn't enough*: see the table. Other trials in the second pass succeed by guessing (`way`
  for `way.asked`) and are paid for again at each level.
- *It isn't quite the same question.* The other names are of older unknowns, which may depend on
  fewer variables. A comparison solved in the trial can be refused in the held check, and the
  way tried after a refusal may succeed. To rule that out, the unifier would have to note every
  older unknown it tried to solve during the trial, attempts undone included. In the example
  there are hundreds.

**Idea 2: no second pass.** The first pass's error stands.

Steps, in M; with idea 2 they grow about as the square of the laws [measured]:

| program | today | idea 1 | idea 2 |
|---|---|---|---|
| 1 law, wrong | 42.3 | | 42.3 |
| 2 laws, wrong | 1,469 | 1,235 | 226 |
| 3 laws, wrong | 4,292 | 2,877 | 502 |
| 5 laws, wrong | not run | | 1,370 |
| 7 laws, wrong | not run | | 2,724 |
| `paidKeeps`, wrong | none in 4,000 (§12) | none: stopped at the limit, 10,000 | 444 |
| 1, 2, 3 laws, right | 2 laws 20.8, 3 laws 31.2 | 2 laws 20.8 | 10.7, 20.8, 31.2 |

The error is better too. With 3 laws the first pass points at the arm with the mistake
(``expected `Within most after`, but this has type `Within most shop` ``). Today's points at the
third law (`` `way` here, but `way.asked.asked` is expected ``), a guess of the second pass that
nobody wrote.

**No longer recommended: idea 2** (27 December, after the lane). Over the three projects
[measured by Overmind], `lambdas_held` never runs in `aoc/` or `games/rogue/`; in `tools/fmt/` it
runs 41 times and rescues one proof, `Syntax.GoodItemProofs.readsAtFraction`, which is nested laws
written with no thought of it. Without the second pass that proof would be refused as written
[inferred from the trace, not tried in a build]. What is left to try is a second pass that costs
less, or a bound that the two known rescues stay well inside; neither is measured. The reasoning
for idea 2 as the lane left it follows.

What it could refuse is a program where an outer lambda has to succeed
*before* the goal is known, by holding an inner one, for its application to be typed at all. In the
one such program we have, naming the inner call's implicit says what the trial would have. Before
it is merged, `STITCHWORT_RETRY_METRICS` over `aoc/`, `games/rogue/` and `tools/fmt/` should show no
`lambdas_held` rescue. The alternative is to keep the second pass but end it after, say, four
times the steps of the first. That bounds the cost of a wrong proof and refuses less, but whether
a proof is accepted would then depend on a count of steps.

**The bakery has none of this.** With `hear` writing `Declined` past `settle`'s guard, `toldSteps`
takes 324.5 M steps, and 46.4 M when right [measured]. `lambdas_held` doesn't fire. Of the
retries that hold others, `checked_further` fires once and `unfold_path` twice, once in each of its
checks, and all fail. The proof is one `cases … then`, tried in each. What each one repeats wasn't
measured apart; §12's "a little under half" stands. `answeredSteps`, wrong for the same reason,
takes 58.6 M.

**What is left** after idea 2 is the price of one trial. In `raisedKeeps` the comparison of
`testing`'s type with a goal of unknowns unfolds `Rest` and runs both handlers: 4.5 M steps and
477,000 lines of `STITCHWORT_TRACE_UNIFY` before the lambda is looked at.

The throwaway build is [SW-8740-throwaway.patch.txt](../reviews/SW-8740-throwaway.patch.txt): both
ideas, and a trace of each trial. The figures for idea 2 are its own: idea 1's check never applied
in a first pass (looked at with 3 laws).

### A second go: what the second pass must do, and what it could cost

SW-8740, on `lane/SW-8740-cheaper`, against `73cebe7ffc`. Nothing is built. Each second pass found that
is much cheaper refuses a program accepted today, written down below. That is Matt's to decide.

**What the two rescues need** [measured, by traces]. In both, a lambda has to succeed where it
stands, before its application is compared with the goal, by holding one inside it:

| | the lambda | held inside it | what its success tells the application |
|---|---|---|---|
| `lambda-held-for-a-later-lambda.sw` | `n => step …` | `s => given s.fst`, for `step`'s expected type, which says `c := True` | `b := True`, which the first lambda needs |
| `readsAtFraction` (line 763) | `read1 … =>` | `read2 … =>` of the inner `readsAtThenMoved` (line 770) | `j`, what is read next. Without it the comparison itself fails: `let y := …; ?j ()` against the goal |

So the first pass's comparison left `b` unknown in one, and failed in the other. In the wrong proofs
of *n laws* it does neither: each law is known in full once compared.

**No answer can be used again** [measured]. With 2 laws, the 18 checks of lambdas that fail in a second
pass ask 18 different questions, by goal, context, unknowns with their types, and rules in force; by
goal and context alone, 16. So remembering failures saves nothing here.

**What was tried.**

- *The rule*: elaborate again only where the first pass left something unknown: a lambda had been put
  off, and the comparison failed or left an unknown in a held lambda's type.
- *The rule, there*: the same, but only that application is elaborated again, not the outermost.
- *The rule with guesses*: *there*, and an unknown counts as left also where the comparison had to match
  the arguments of two calls to solve it (`Attempt::lossy`, or any but the plain comparison).
- *One trial deep*: hold lambdas inside one trial, but not in a trial inside a trial.

Steps, in M [measured; "today" of the first four rows is the table above]:

| program | today | first pass alone | one trial deep | rule | there | with guesses |
|---|---|---|---|---|---|---|
| 1 law, wrong | 42.3 | 42.3 | 42.3 | 42.5 | | |
| 2 laws, wrong | 1,469 | 226 | 1,148 | 227 | 227 | 2,095 |
| 3 laws, wrong | 4,292 | 502 | | 503 | 503 | |
| 5 laws, wrong | not run | 1,370 | | 1,375 | | |
| 3 laws, the second about another total | 2,899 | 253 | | 2,899 | 1,261 | |
| `paidKeeps`, wrong | none in 10,000 | 444 | | none in 4,000 | none in 2,000 | |
| 2 laws, right; 3 laws, right | 20.8; 31.2 | the same | | 20.9; 31.4 | 20.9; 31.4 | 3 laws 31.4 |
| the two rescues | accepted | refused | accepted | accepted | accepted | accepted |
| `SW-8740-misled` | accepted | refused | accepted | **refused** | **refused** | accepted |
| `SW-8740-misled-twice` | accepted | refused | **refused** | **refused** | **refused** | accepted |

The two `paidKeeps` runs were stopped by time (560 and 580 s), not by the limit. The 2,095 counts as guesses
what `Attempt::lossy` notes; the two `misled` programs need the other half of that rule too.

- *The rule* costs nothing where the mistake is in an arm. Where a law doesn't fit its goal, as in the
  fifth row and in `paidKeeps`, the comparison fails, as it does in `readsAtFraction`, so the second
  pass is made. *There* saves the levels outside the mistake; those inside it still double.
- *With guesses* it accepts all the programs here, and saves nothing: a law about a
  handler is itself compared with its goal by such a match, at every level.
- *One trial deep* is too dear: one trial with lambdas held costs several first passes.

**What the rule refuses.** In [SW-8740-misled](../reviews/repros/SW-8740-misled.sw.txt), `Claim ?b n`
against `Claim False n` is stuck on `b`, and the comparison takes `b := False`. `Claim True n` is the
same proposition, and with `b := False` the first lambda is wrong. Today's second pass learns `b :=
True` from the second lambda before it compares. `law [b := True]` in the program is accepted by the
rule too [tried]. [SW-8740-misled-twice](../reviews/repros/SW-8740-misled-twice.sw.txt) does it at two
levels, which defeats one trial deep; any fixed number of levels can be defeated so [inferred].

**What would help `paidKeeps`** [not tried]. The unifier would have to say *why* a comparison failed:
at two parts without unknowns that can never be equal, reached only through heads that can't unfold
(`sum + amount == total` against `sum == total`), or at one that waits for an unknown (`?j ()`). After
the first, no lambda's success can help, so the rule need not elaborate again there, and it refuses
nothing more for that.

**For Matt.** May a proof like `SW-8740-misled` be refused, with an error at the lambda, so that a wrong
proof of nested laws costs what the first pass does? Recommendation: yes, with *the rule, there* and
the unifier's reason, since without the reason `paidKeeps` still has no verdict; and only once the shadow
has found no such proof in `aoc/`, `games/rogue/`, `tools/fmt/` and the library. If no, the second pass
stays as it is: nothing found keeps every program and is cheaper.

The patch, with how to use it and its shadow (which runs today's second pass wherever the rule leaves
it out, and says where that succeeds), is
[SW-8740-second-pass.patch.txt](../reviews/SW-8740-second-pass.patch.txt). The shadow of *the rule, there*
was run on `Syntax.GoodItemProofs` and what it imports (24 namespaces): it found nothing.

## 17. A right proof refused after many retries (27 December 2026)

SW-8789, from trial 15: a rule about a handler that tests a date and then adds a
row in a transaction, to a table with a check on two dates of the row, had no
verdict after 500 M steps. The retries were §2.2's `match_named`, doubling for
each nested `match`; what made them run was new.

- The `match` on the test can't be made on the goal as written, and is made on
  the goal computed out.
- Reading that goal back leaves a field of a record written out,
  `{ id = 1, starts, ends }.starts`. A probe in `visit` (`crates/core/src/value.rs`)
  saw it come from the branch for a stuck field of a call: the call,
  `Sql.Made.row …`, is read back and computes to a record by then, and the
  field is put on it as it was.
- `match ran: (add …).onModel way.asked shop` looks for the normal form of its
  scrutinee, which has `starts` there. The two are equal, but the test for an
  occurrence compares terms. So the goal was left as it was in every arm, and
  each arm failed.

The mend is in the late search (`normal_in_computed`): where the one scrutinee is
found nowhere, it is looked for once more with such fields taken in both. As with
the rest of that search, a `match` that used it and fails is made again without it.

| program | steps before | steps after |
| --- | --- | --- |
| the trial's rule in one piece | none after 500 M | 300 M, 42 s |
| `match-saved-add-after-date-test.sw` | refused, 109 M | 12.1 M, 1.0 s |
| the trial's `hiredAtKeeps` | 181 M | 181 M |

Left: the read-back could take the field itself, in `crates/core`, and the 300 M
steps, which are not looked into.

## 18. A `match` that failed before its type mattered (27 December 2026)

SW-8761. A `match` whose expected type holds an unknown that could depend on what is matched
is checked with the unknown kept from depending on it, and if that fails, against the type as
it is (`match_apart`, SW-8043). The second way assumed that the first failed because of the
unknown. In a function that performs, each local function `let level := () => …` is such a
`match`, on its `()`: a mistake in the innermost of *n* was found 2ⁿ times, though none of
their result types had been compared with anything yet.

**What is built.** The first way's unknowns are watched (`MetaStore::watch`): if it failed and
nothing had looked at one of them, nor solved one, the second would fail at the same place,
since the unknowns are all that differs. Then its error is the answer. Every force, read-back
and comparison that meets an unknown asks for its solution, and that is a look, undone or not.
Two kinds aren't:

- Asking what form a type has (`Ctx::form`): a data type, a computation, or an unknown. An
  unknown is one whatever it is applied to.
- Whether the goal mentions the `()` of `() => …` (`unit_parameter`). The answer differs, but
  the body is checked either way, and can't name the `()`.

A program whose type does depend on what is matched is still tried both ways.

| levels | `match_apart` fired, before | after |
|---|---|---|
| 3 | 7 | 0 |
| 6 | 63 | 0 |
| 9 | 511 | 0 |

[measured] The same with `(a, b) => …`. Not with `x => match x with …`, still 63 at 6 levels:
each level reads its arms' goal, where what the unknown is applied to does show.

**What is left.** In a function that performs nothing, the same nesting makes `pure_first`
run 3ⁿ⁻¹ times: 9 at 3 levels, 243 at 6. That is another retry, in the second check.

(Mended since: section 20.)

## 19. A `match` on a test that the program no longer makes (27 December 2026)

SW-8809, from trial 16. Somebody changes an `if` in a service that has proofs,
`pieces > row.pieces` to `pieces > row.pieces + 1`, and the proof still matches on the old
test. The right error was known after 4 s and printed after 85 s in the trial's small program;
in its project nothing was printed in 590 s.

**What the steps went on** [measured, `movedKeeps`, five `match`es deep, batch 89's compiler]:

| | the body as | M steps |
|---|---|---|
| first check | written, with the `match_named` retry of each `match` | 30 |
| | `variables_body` | 30 |
| | `propositions_body`, both of these again | 60 |
| `checked_further` | all of it once more, each `match` also as plain code (`pure_first`, 2,144 times) | 561 |

Every retry failed. The last row, four fifths, was made for nothing: the second check is for a
declaration with a call that can't be judged (§14), and there was none. Two things said there was:

- **A field of an arm's name.** §14 lets `row` alone be judged, and left `row.pieces`. A proof
  about a changed test says `row.pieces` again, so it always met this.
- **The search for a better message.** To say what the goal waits for, `near.rs` reads what the
  later `match`es are on. One of them named a variable of the arm between, which means nothing
  outside it, so its call couldn't be judged; and that was noted as if the program had it.

**What is built.**

- `bound_names.rs` keeps the type that §14 reads for its *no*, and `row.pieces` performs nothing
  where the receiver's type and the field's are both data types known in full with no computation
  in them, and the field takes no default. As in §14 it only ever says *no*.
- The search leaves out a `match` that names what an arm on the way binds; and whatever a search
  that only words an error notes for the second check is dropped (`known_arms::uncounted`).

**Why nothing accepted is refused.** The first check already takes a call it can't judge to perform
nothing, so it is the same check as before. The second differs from the first in running such calls,
and in trying further where a tactic noted that there was more to try. With no such call and no such
note from the program itself, it would be the first check again. What is left to argue is a field
that was run in the second check and isn't now: it is a value of a data type, and there is nothing in it
to run. That was also checked: [SW-8809-shadow.patch.txt](../reviews/SW-8809-shadow.patch.txt) makes the
old second check wherever the new rules leave it out or differ in it, and says if it succeeds. It
never did, over 79 small programs and 17 of the examples; those that reach the rule are in
[SW-8809-probes.sw.txt](../reviews/SW-8809-probes.sw.txt).

| M steps | right | before | after |
|---|---|---|---|
| `failed_arm_cost/stale.sw` | 2.4 | 47.4 | 16.8 |
| the trial's `stale.sw` | 3.8 | 681 | 119.5 |
| the same, its test and writes in helpers | | over 500, not ended | 185 |
| the project's `takeThen` | 30 | not ended in 268 s | 527 |

[measured] `takeThen` was measured alone, with the laws after it left out: 59 s on a machine at
load 25, where the right proof takes 3.3 s.

**What is left.**

- **The first check itself.** `takeThen` is checked four times over in it, 260 M steps for each
  reading of its propositions, and a failing comparison costs 10 M to 43 M. `propositions_body` can't
  be left out by the argument above: it reads the hypotheses differently.
- **A project's namespace that fails is checked twice** with more than one job, once by a
  worker and once for the report (`parallel.rs`).

**The project's message** (SW-8824). It didn't name the changed test, `(reservedOn shelf
product).fetch + … > …`, though the comparison was in the goal [measured, by printing what `near.rs`
is given]. Three things hid it, none of them the read itself:

- `a > b` with an `a` that is computed is elaborated as `(x => b < x) a`, which has no argument
  to open. It is reduced first now. With plain operands there is no such lambda, so a plain test was
  named.
- The scrutinee is the proposition `Int.LessThan b a`, and a goal computed past an earlier step has
  the `Bool` that decides it, `Int.less b a`. Both are looked for.
- The project's goal is over 50,000 parts, more than a search for a message may read back. The
  goal is then not read; what it waits for still is, which takes one small part of it. The
  note says no more than that: "the goal's next test is …, not this one".

Where the test is the program's first step, the goal isn't computed yet and the read is still to come
in it. There too the test is found as what the goal waits for.

## 20. A mistake in the function a block starts with (27 December 2026)

SW-8796. In a function that performs nothing, `let f0 := () => …; f0 ()` nested *n* deep found
the innermost mistake 3ⁿ⁻¹ times, in the second check, where `f0 ()` can't be judged before it
is elaborated.

**Why three.** The body of a lambda that may perform is elaborated

1. as plain code, to see whether it is to be run,
2. in the empty row, where that failed (`pure_first`), and
3. as a computation in a row of its own, where both failed.

None can be left out as such: a call in the block may lack nothing but a row. But the block
starts with `let f1 := () => …`, and a lambda performs nothing by itself. All three elaborate it
as written, with the same expected of it, after the same things. An error in it is the same in
each, whatever it is about.

**What is built.** Such an error gets the mark of SW-8704 (`unavoidable.rs`, "In a block", has
the argument, and what else could differ between the three), so what is around it is neither run
nor tried again. The errors of other wrong arms, which the run used to find again, are kept.

Fires of `pure_first` [measured]:

| the nest | 3 levels, before | after | 5 levels, before | after |
|---|---|---|---|---|
| `let f := () => …` | 9 | 0 | 81 | 0 |
| `let f: () → Nat := () => …` | 31 | 0 | 511 | 0 |
| `(a, b) => …`, or `match \| None => … \| Some x => …` | 9 | 4 | 81 | 40 |
| two plain `let`s before each | 75 | 32 | 1,875 | 512 |
| another `() => …` before each | 75 | 55 | 1,875 | 1,375 |

At 6 levels the first went from 243 to 0.

**What is left** are the last three rows, which still grow fast:

- *A `let` before it in the block.* An error isn't carried past one, even `let one := 1`, whose
  variable is the same in every way. A rule for those that are mended this row (0 at both depths),
  but it was left out: it needed a longer list of conditions, and no right program was found
  that a wrong one would refuse, nor a proof that there is none.
- *A parameter with no type.* While a body is only asked about, its parameters aren't known to be
  a lambda's, and a `match` can fail for that alone. So nothing is marked while such a type isn't
  worked out.
- *A helper to come.* `() => …` drafts one, which computes only in the next attempt. An error
  after it might be mended by that, so it isn't carried past that `let`.

## 21. The receiver of a dot call, inferred twice (27 December 2026)

SW-8780. A wrong argument inside *n* calls that are worked out and
perform, with a dot call on each result, took twice the steps for each level more:

```text
((pick (Some lf) lf) (((pick (Some lst) lst) ()).take "a")).reverse
```

**Why.** Not a retry that is counted: `pure_first` fires once each time the innermost argument
is reached, and that is what doubled. `x.reverse` is elaborated as `List.reverse x`, and to find
that it is `List`'s, `x` is inferred and that is undone (`dot::prefix_form`). Where `x` failed,
its error was dropped and the call elaborated by dot notation, which infers `x` first. That is
the same inference from the same state, so it fails the same. With an `x` that has another such
call in an argument, each level did all below it twice.

**What is built.** The error is kept for that second time (`dot::FailedReceiver`, which has the
argument), in one place, and is given again only if the call, the solutions, all else the
attempt keeps, the context and the rules in force are what they were and nothing was undone in
between. It isn't kept if it waits for more to be known, is for want of room, or if the receiver
left more than warnings beside it: a drafted helper, another arm's error, an open goal, or notes
for the editor. It needs no marks (`unavoidable.rs`) and no bound by steps.

| levels | steps, before | after | `pure_first` fired, before | after |
|---|---|---|---|---|
| 4 | 151,217 | 75,237 | 45 | 21 |
| 8 | 2,605,241 | 298,327 | 765 | 73 |
| 16 | no verdict in a minute | 1,491,863 | | 273 |

[measured]

**What is left.**

- The steps grow as the square of the depth: each level is tried as plain code, all the way
  down, before it is run.
- With code navigation on (the language server, `check --index`) the steps still doubled: section
  28 mends that.
- Nor is it kept for a receiver that had several wrong arms or drafted a helper before it
  failed, which can still double. A `match` with one wrong arm at each level doesn't: 602,117
  steps to 131,346 at 6 levels [measured].
- With each call in a lambda given to the last (`lf (xs.map (x => (…).length))`), other retries
  fire at each level too: section 28.

## 22. What a signature rules out in every way (27 December 2026)

SW-8848 and SW-8849, from trial 17. (Section 20 is SW-8796's and 21 SW-8780's.) The design and its
programs are in [SW-8848-failed-definition-search.md](../reviews/SW-8848-failed-definition-search.md).

Two errors were found at once and then again in every other way of checking the proof:

- **A pattern on a type that failed.** `Short` has an error, so a stand-in takes its place, which
  computes to nothing. `let (kind, …) := needed row …`, whose type is `Short …`, then can't be right.
- **A missing field.** `house.onHand`, where `(house: House)` is written and no `onHand` is in scope.

Ending the search at such an error wherever the type is worked out would refuse right proofs. The first
way may solve a type parameter from the goal and the second from the arguments, so `x => x.stock` can be
wrong while `x` is an `Other` and right once it is a `House`. The same goes for a pattern, and for a dot
call on `x`, whose function is another one then.

**What is built.** `signature_types.rs` says of an expression what a signature or an annotation says of
its type, with every argument left open. It knows a plain name applied to plain arguments, a parameter
with a written type, and a `let` of either. The two errors are certain (`Diagnostic::with_certain`) where
that alone gives the failed definition, or the data type. All retries heed a certain error already.

**Not covered**, so tried in every way as before: a value from a dot call (`books.needed x`), a lambda's
plain parameter, a pattern's variable, a type that a `match` works out further, and a `match` on several
things.

**Why nothing accepted is refused.** What a signature has at its head for all arguments it has for those
of any way, and names are found in the scope alone. "Failed" is final: a stand-in is made when the
check of a definition, and of its whole recursive group, has ended. Assumed and not proved: that every
way elaborates what is written. The rule for names (SW-8667) assumes that too.

The trial, whole project, with both rules [measured by the coordinator, the same warm cache on both sides]:

| | M steps before | after | time before | after |
|---|---|---|---|---|
| `receivedNeeded` (a pattern on `Short`) | 741.0 | 14.5 | 229 s | 5.4 s |
| `noticedKeeps` (a missing field), each of two rounds | 476.2 | 18.1 | 162 to 205 s | 7 s |

All 143 retries of `receivedNeeded` and all 101 of `noticedKeeps` had failed. A small proof under *n* named
`match`es, thousands of steps [measured]:

| *n* | right | pattern on a failed type, before | after | missing field, before | after |
|---|---|---|---|---|---|
| 2 | 2.7 | 5.0 | 2.3 | 3.0 | 1.7 |
| 4 | 6.8 | 15.3 | 4.3 | 10.9 | 3.5 |
| 6 | 12.9 | 35.7 | 7.2 | 27.9 | 6.1 |

**The alarm.** A shadow compiler goes on trying where a mark would stop and says if a later way succeeds.
As built, none did on 13 small programs [measured]. Told to mark by the worked-out type instead, the same
compiler reported nine right proofs: six for the pattern (`apart`, `apartFirst`, `apartMatch`, `byLet`,
`byParameter`, and `opened`, a dot call on a plain parameter) and three for the field (`field`,
`lambdaField`, `lambdaFirst`). `opened` and `field` are in
[right-beside-a-failed-definition.sw](../../examples/reject/right-beside-a-failed-definition.sw).

**Tried and dropped:** a smaller allowance of steps once a declaration is known to mention a failed one. For
every allowance there is a right theorem that needs more, so it would be reported.

## 23. What an undone try found in other arms (27 December 2026)

SW-8823, SW-8819. A `match` checks all its arms and fails with one error; the others were noted
aside (`Attempt::branch_errors`) and reported after it. But undoing a try drops what it noted. So
where a try was undone and its error reported all the same, one arm was reported, and the next only
once that was mended.

**Measured** on 450 random definitions of nested `match`es in arguments, receivers and lambdas,
852 wrong arms at known places: 120 weren't reported, in 85 definitions. Now 24 are missed, in
16. No error is at an arm that is right, but for one that was there before, and none is given twice.

**What is built.** An error takes the others with it (`Detail::beside`) wherever its try is undone:
`Snapshot::restore_with`, `Said::again_with`, `undo::transaction`. If the error is dropped, so are
they. They are put in the report once the declaration has failed for good.

- *Nothing decides on them.* They aren't in `branch_errors`, which `cases_followed`,
  `one_by_one` and `failed_part` read to choose what is tried next. So the tries are the same, and
  with them what is accepted, the terms and the steps.
- *Only an arm that is wrong in every try.* Where another way was tried and failed too, and the
  first error is the one reported, only those of its others stay that are where the second found
  one (`undo::wrong_too`). An arm that is right once it is run fails in the first check, which
  leaves its calls as written, and must not be reported.
- *Each once.* Two tries around an arm may both have noted its error. The list is flat and has each
  error once, so it is as long as the arms that are wrong, not doubled at each level.
- *Not one that waits for a run, beside a certain error.* A name that means nothing, or a field that a
  signature rules out (section 22), ends the search before anything is run. An arm that fails
  because a computation in it wasn't run may then be right, and isn't told. (Beside an unknown name
  it was, before.)
- *Not in other words.* One at a place that is reported already isn't added.
- *One for each `match` on the wrong thing.* Where a `match` in a proof is on something its goal
  hasn't got, every arm fails for that. The search for a near miss notes such a `match`
  (`SaidWhere::elsewhere`), and one error in its arms is enough. That can hold back a mistake of
  another kind in a second arm of it, until the first is mended.

**An arm that ran out** (SW-8819) stops the check of its `match`, and the error of a wrong arm
before it was dropped. It goes beside the resource error now and is reported in its place, with a
note, as SW-8807 does for another way that ran out. Not one that the second check might mend: at a
tactic with more to try, or about a computation not run yet.

**What is left.** *An arm after one that ran out* isn't checked: there are no steps left to check it
with. (Two more that stood here, `if` and an error that no run can avoid, are in section 24.)


## 24. The other branch of an `if`, and arms that weren't run (27 December 2026)

SW-8899, SW-8904, SW-8900.

**An `if`** stopped at its first wrong branch, and so did a guarded arm, whose arms below are the
`else` of its guard. Going on to the other branch in every try would take steps in programs that are
right, where a try of an `if` fails and the next succeeds, and could leave notes that change which
tries are made. So a failed `if` only notes the branch it didn't come to. Once the declaration has
failed for good, and the error about to be reported is in such an `if`'s first branch, the body is
checked once more, only for messages (`both_branches.rs`, `Site::BothBranches`). Each `if` goes on
then, and only errors in the branches not come to before are taken from it. That check may take as
many steps as the declaration took to fail, or five million if that is more. There is one, whatever
the nesting.

**An arm that awaits a run.** `Detail::unrun` marks an error whose cause is that a computation wasn't
run, and tries are chosen by it. Most mismatches of a computation lack it: `(if c then twice else
twice) 1 + 1`, or that call as an argument. `Detail::awaits_run` marks those too, and only what is
*told* is decided by it. Beside a certain error, or one that no run can avoid (section 20), another
arm's error is told unless it awaits a run. Where the second check got past such an error, it isn't
told.

The mark is asked for at every mismatch, so what it looks at is bounded: of a data type's arguments only
those that are types, since computing a value may not end (`n + 2^128`, one `Succ` at a time), and
10,000 steps in all. Past those the error is marked: it is then at worst told after the one beside it is
mended, where an unmarked one could blame a right arm.

**The type of a wrong arm** (SW-8900). With no type expected of it, a `match` has the type its first
arm gives it. If that arm is the wrong one, the right ones are compared with its type. Where one way
knew the type and the next didn't, the first's error was reported, with what the second had
noted of other arms. Errors in such a `match` are marked (`Detail::type_from_arm`), and those
the second noted are dropped then (`undo::wrong_too_noted`). No other try is needed.

An error dropped this way stays among those noted, marked `Detail::untold`: which part of a body is
tried again, and which test facts are built, is read from them, so the tries stay the same.

**Measured** on random definitions of nested `match`es and `if`s in arguments, receivers and `let`s, with
mistakes at known places:

| | wrong places | not told, before | after | right arms told, before | after |
|---|---|---|---|---|---|
| 570 that may perform | 1,977 | 1,118 | 277 | 58 | 1 |
| 800 that don't | 1,577 | 563 | 93 | 2 | 0 |

None is told twice.

**What is left.**

- *After a wrong value of a `let`* the lines below aren't checked, so a mistake there is told once the
  value is right.
- *A body with a syntax error*, and statements, aren't checked the last time.
- *An `if` checked with the last look's steps used up* tells its first branch only.

## 25. A `match` on the wrong query, with a large goal (27 December 2026)

SW-8883. A proof about a service matches on one query where the handler asks another
(`movedKeeps`, trial 18's C1). Each way of checking it fails, but the check went on: stopped
at 332 s and 2,000 M steps in one run, over 600 s and 4,000 M in the trial. It ends by itself
now, with its errors at the arms: 136 s and 1,500 M steps for the theorem [measured, on a busy
machine].

**What the time went on.** Three things, each a multiple of the one before.

- *Arms weren't remembered.* Known arms (SW-8326, the cure for 2ⁿ checks under `n` nested `match`es)
  compare a goal by its term, up to 200,000 nodes. This goal has 629,440, as the program after four
  queries is written out in it. So no slow arm was kept and each level doubled the work.
- *Nor were they with the partial unfold off.* The way without it checked every arm again, though most
  had kept nothing of a partial unfold and were asked the same.
- *The whole body was checked twice*, the second time with named conditions restated. The one that
  would be restated, `… ≥ mostToCome`, is in an arm after the wrong `match`, which fails already.

**What is built.** Nothing is skipped for a message, a code or a name.

- An arm with a goal of up to 1,000,000 nodes is kept, if checking it took at least twice the steps of
  reading that. All the arms kept hold 8,000,000 nodes at most between them, their hypotheses
  included and equal goals counted once; past that the oldest go.
- An arm that kept nothing of a partial unfold is known with that search off too. It counts the same
  thing as `unfold_path::retried`, which already tries no second way where nothing was kept.
- The body isn't checked again with its propositions settled if what failed can't differ then. A
  proposition counts unless it is restated the same; or its arm is a proof that passed, with nothing
  open around it; or the first arm of the `match` around it to fail does so with no such proposition
  in it, as the `match` then fails in both. Nor may the first check have left the second a helper,
  a fact it may build, or a further try that ran out of steps.

**What reads a failure that is skipped.** An arm answered from memory fails only where its failure is
undone, as before; its last way is still checked in full, for the error and the helpers drafted. The
notes it left are given again, now with whether it had a proposition that differs. In the second of the
two checks with tactics trying further (`further.rs`) the errors of all arms are read, so there
the rule about the first arm to fail isn't used.

**What is left** in those 136 s: the first way, and the last way of each `match` in full, of which
about half is comparing at the failing arms and about a quarter wording which case an arm is in
(`arm_display::case_note`), a note worked out for every way and mostly thrown away.

**The shadow** ([the patch](../reviews/SW-8883-shadow.patch.txt)) only counts what would be skipped, and
checks it all the same. Nothing it would have skipped passed: in the 1,429 accept examples, the
library and trials 14 and 15, where nothing was skipped at all, so they say little; and in 392 reject
examples with a `match`, 40 examples with two arms swapped, and trial 14 with a wrong test in one
proof, where a few arms and bodies were.

## 26. What is behind a wrong condition (28 December 2026)

SW-8920, SW-8924, SW-8925.

**A wrong condition** hid both branches of its `if`, and a wrong guard hid its arm and all the arms
below: neither had been come to, so section 24's last check wasn't asked for. Now the condition's
failure is noted as a wrong first branch's is, with every branch as not come to, and the same last check
goes on past it. There is still one, and nothing is done in a declaration that is accepted.

The branches are checked on a test nothing is known of. What a branch needs from the right condition
can't be known, so what might be wrong only for want of that isn't told (the list is in
`both_branches.rs`): what a proof search says, anything that uses the condition's proof `h`, an error
that a run might mend, all but certain errors in a proof, and an `if` line's branch. To keep searches
from failing, a false fact is in scope beside the test. Its name matters: `cases` doesn't see a fact
named `_` behind the branch's own.

**An arm that awaits a run** beside a certain error isn't told (section 24). An `if` or a guard in which
it is the first branch had its other branches hidden then, since the last check was asked for only by
errors that are told. It is asked for by those too.

**Measured** with `wrong-arms`, 1,000 definitions of each seed:

| | mistakes | not told, before | after | right lines blamed, before | after |
|---|---|---|---|---|---|
| `--seed 1`, may perform | 1,745 | 778 | 317 | 8 | 10 |
| `--seed 1`, don't | 1,738 | 659 | 187 | 0 | 0 |
| `--seed 5001`, may perform | 1,573 | 627 | 187 | 7 | 5 |
| `--seed 5001`, don't | 1,787 | 709 | 226 | 0 | 0 |
| `--seed 1 --conditions 0`, may perform | 1,453 | 268 | 235 | 11 | 11 |
| `--seed 1 --conditions 0`, don't | 1,424 | 142 | 142 | 0 | 0 |

The two lines more in the first row are of seed 242: `f ((if c then twice else twice) 1)` in an arm of a
`let`'s `match`. With the wrong condition above them mended, they were blamed before as well.

**What it costs.** Of the 1,000 definitions of `--seed 1`, the right versions take the same steps and
their terms have the same size, but for the 46 that are refused all the same. The wrong ones take 55.0 M
steps in all for 44.5 M; half take at most 1% more, and one in ten 6.8 times as many or more. A
definition that failed at a condition at its top is the worst: its branches had never been looked at, so
1,038 steps became 162,555 (`--seed 277`). The most that any one takes is what it was, 1.4 M.

**A field of an argument that can't be judged** (SW-8924). In `into ((if q then f else g) n) (v =>
v.nosuch 1)` the argument is run before the call only once checking it as written has failed. As written,
`v` is the computation, so the first error was that the lambda performs. The second, with the argument
run, said that `Nat` has no field `nosuch`, and was dropped. It is the one reported now where the first is
about an ability, as for the same call by name.

**The arms that kept nothing of the partial unfold** (SW-8925). An arm that failed with that search on is
known to fail with it off, if it kept nothing of it (section 25). Nothing in the tests needed that rule. It
matters: 1,604 M steps without it and 1,123 M with for the proof of a service, 39 M and 30 M for one with a
wrong test after a right one and before four more. That one is now a test (`failed_arm_cost/later.sw`).

**What is left.**

Nothing that stood here: a wrong `let`, an `if` line with a wrong condition, and a right arm compared with a
wrong one's type are in section 29.

## 27. The right arms beside a wrong one (28 December 2026)

SW-8929, SW-8913. In a function that may perform, right arms were still blamed for a wrong one. What is
tried, in what order, and what each try gives back are as before: only what is told changed. The seeds
are of `dev/wrong-arms`.

**The plain way was told, not the run.** Where an expression may perform, it is tried as plain code, and
then run. Where both failed, the plain way's errors were told, with those of the arms that only a run
gets past. Now the errors told are those the run found, in the plain way's words where they are the same
(`undo::told_by_run`). The error given back is still the plain way's, since tries are chosen by it, but
marked `Detail::untold` if the run didn't find it. Seed 104989.

**An ability the function does allow.** The plain way of a value is tried in the empty row too, where
any call that performs is refused. An error that no run avoids (section 20) then ends it with no run, and
those refusals were told beside it, though the function's type allows the ability. `Ctx::row_around`
is the row of the computation around, with what a `handle` adds, and an ability refused elsewhere is marked
`Detail::told_if_run` if that row allows it. In a function that may not perform it, nothing is marked: the
refusal is right there, and told. Seed 100613.

**A `match` on a computation.** "These patterns match a `Nat`, but the argument has type `{Ask} Nat`" is at
the whole `match`, so a mistake that the run found in one of its arms counted as the same one. Now what was
found inside is told in its place (`undo::found_past`), unless the run refused something there too.

**What decides and what is told are kept apart.** Which of two checks' errors is handed on, and by its kind
which try comes next, goes by the errors a try found and by which of them a run might mend. A test shows
that this matters: it is checked as one that may fail only if its error is about an ability. With the marks
above counting for that, the second check's mismatch was handed on in place of the first's ability, and a
test that is right was refused (`test-may-fail-after-a-computed-call.sw`; section 26's SW-8924 did it).
So an error carries two marks: `Detail::untold` if it only decides, `Detail::unnoted` if it is only told.
What decides reads `Diagnostic::awaits_run` and `undo::found_too`; what is told, `told_if_run` and
`told_too`. A unit test of `undo.rs` has the one side unchanged by the other.

**The first arm of an argument** (seed 111713). In `f (match n with …)` with an arm that performs, the
`match` is run before the call, with nothing expected of it, and has the type its first arm gives. If that
is the wrong one, it wasn't told, and the right ones were. Expecting the parameter's type there would change
the terms of accepted programs. So the last check of section 24 does it, only for messages, and what it
finds in such an argument replaces what was told there. That check is made for one more reason, but there
is still one: a body that fails is checked six times at most.

**A function without types after a wrong one** (SW-8913). In a `match` of which no type is expected, the arm
`k => k + 1` has the type of `k` from an arm before it. If that arm is a function and failed, the later
one isn't told as wanting types. If it isn't a function, or no arm says what `k` is, it is.

**Measured**, seeds 100000 to 102999, of which 124 are refused by both:

| | wrong places | not told, before | after | right lines blamed, before | after |
|---|---|---|---|---|---|
| 1,328 that may perform | 4,767 | 1,999 | 1,987 | 12 | 0 |
| 1,548 that don't | 5,451 | 2,042 | 2,041 | 1 | 0 |

That is against batch 98. Batch 99, which looks at both branches of an `if` (section 26), leaves 727 and
540 untold on the same definitions and blames 11 and 4 right lines; with this section's change as well it
is 715 and 532, and none. No definition has more left untold than with batch 99.

**What is left.**

- *An argument whose check ends early*, at a name that isn't in scope, keeps the first check's errors in the
  arms the last one didn't run, so a right arm there may still be blamed.

## 28. A mistake in nested lambdas (28 December 2026)

SW-8841. In `lf (xs.map (x => (lf (xs.map (y => (xs.take "a").length))).length))` a lambda is checked
where it stands, again after what is expected of its call (`lambda_late`), and both again with that
propagated into the call and without, as plain code and run. So each level took four to six times the
steps of the one inside it.

**What is built.** The error of a lambda, and of a dot call's receiver, is kept for the attempt at the body
and given again wherever the same is asked (`known_arms::failing_once`). No retry is cut: each still
fires, and finds the error at once. The same is asked if all that a known arm compares is the same
(section 25), and the expected type.

- *It is given in the last way too*, where an arm's error is given only in one that is undone. So a failure is
  kept only if it left nothing but its error, once undone: no helper, no warning, no other arm's error, no
  note on a row outside it or seed for one.
- *Unknowns are compared by what they are*, not by number: a lambda is mostly checked against `Nat → {?e} ?b`,
  with others each time. All that is recorded of an unknown by its number is compared, or has to be
  nothing (`cases_failed::Unknown`). An error that prints an unknown is given again only for unknowns with the
  same numbers, since the number may be in it (SW-8750).
- *So is that of code that may perform operations* (SW-8750), which is checked as a value and then run:
  `if`s in each other's `else` did that twice a level, and an `if` in a call's argument about five times.
- *An error that a run may mend* (`told_if_run`, section 27), or that is of an ability, isn't kept. A receiver's
  is known only under the same row around it, which is what sets that mark.
- *Every field of the context is compared, or is named with why not* (SW-8943): `Ctx::read_by_checks` takes
  it apart without a `..`, as `known_arms::modes` does the declaration's state, so a new field doesn't
  compile until somebody decides. Of the conditions a proof can't use, only what a note on them reads is
  compared: reading each back doubled the steps of 16 nested `if`s.
- *One that no run can avoid* (`unavoidable.rs`) is marked again where it is given, as about a receiver looked at
  now. With its old number nothing heeded it, and the steps went up.

Steps [measured]; "–" is no verdict in a minute:

| | 2 levels | 4, before | after | 8, before | after | 16, after |
|---|---|---|---|---|---|---|
| `lf (xs.map (x => (…).length))` | 29,174 to 17,381 | 415,842 | 50,322 | – | 187,909 | 1,704,068 |
| `lf (xs.flatMap (x => …))` | 18,546 to 11,429 | 132,274 | 26,916 | 4,652,602 | 108,009 | 545,311 |
| `xs.foldLeft [] (acc x => acc ++ …)` | 20,829 to 15,797 | 279,505 | 61,213 | 37,437,553 | 221,561 | 924,593 |

**In an editor** (SW-8840). A failing receiver has noted what its names refer to and the types of its parts. These
are kept with its error and noted again, the types printed before their unknowns are undone. The dot
calls of section 21 at 12 levels take 748,732 steps with `check --index`, as with a plain check, for
7,763,705, and the index is the same to the byte.

**After an arm that ran out** (SW-8901). Such an arm ends the check, so mistakes in the arms after it
weren't told. Each is looked at once with steps of its own, at most 5 million and 20 million for a `match`
(`arms_after_stop.rs`). The check has failed whatever they are, so nothing is accepted or refused for it.

**What is left.**

- From 8 levels to 16 the steps grow 4 to 5 times for `flatMap` and `foldLeft`, about the square of the
  depth, but 9 times for `map`, about its cube. Why `map` is dearer wasn't looked into.
- A *right* program whose lambdas perform takes four times the steps for each level: 3,158, 13,062 and
  55,199 at 1 to 3. Its retries fail with errors of abilities, which aren't kept.
- Not looked at after an arm that ran out: the arms of a type with indices, those after a guard, and the
  `else` of an `if`.

## 29. The lines below a wrong one (28 December 2026)

SW-8932, SW-8933.

**A wrong `let`** hid every line below it, the most of what was still untold. Now its failure is noted as a
wrong condition's is, with the lines below as not come to, and the last check of section 24 goes on to
them. So it does below a wrong line run for its effects, behind and below an `if` line's wrong condition,
and below its wrong branch. There is still one such check, and nothing is done in a declaration that is
accepted but to look at the line before its first try.

The name is in scope with the type written for it. With none written, its type is what the function that the
value calls gives, if that is plain data whatever the arguments are: `xs.take "a"` is a `List Nat`. Its value
is an unknown. Where nothing says what the type is, a use of the name is an error that isn't told, and what
is beside that use is checked as it is beside any mistake.

What is right only for what the line should have said can't be told from what is wrong, so it isn't told:

- anything but a certain error (a name not in scope, say), in a proof, or where one of the lines below said
  what the value is. The line that said it may be the wrong one, and then the others are compared with that;
- that something isn't known, where the name is used below;
- what a run might mend, and what a proof search says, as behind a wrong condition;
- that an ability isn't allowed, unless the block is known to run with the abilities it has. Else it may have
  been taken for a plain value only because the line failed.

**A guard on what wasn't run** (SW-8933). In `match (if c then twice else twice) n with | k if k < 3 => …`, `k`
is the computation until that is run. A certain error in another arm ends the search before the run, and
the guard was blamed for performing. If a name in the guard has a computation's type, the error is marked
`Detail::told_if_run`. If it is the one that the declaration failed with, the certain one is reported
instead: beside a certain error, none is told that a run might mend.

**Measured** with `wrong-arms`, 1,000 definitions of each seed, against batch 99:

| | mistakes | not told, before | after | right lines blamed, before | after |
|---|---|---|---|---|---|
| `--seed 1`, may perform | 1,745 | 310 | 137 | 0 | 0 |
| `--seed 1`, don't | 1,738 | 184 | 27 | 0 | 0 |
| `--seed 5001`, may perform | 1,573 | 181 | 70 | 0 | 0 |
| `--seed 5001`, don't | 1,787 | 226 | 26 | 0 | 0 |

**What it costs.** The right versions of the 1,000 definitions of `--seed 1` take the same steps where they are
accepted; of the 46 refused by both, 20 differ, as the wrong ones do. The wrong ones take 57.6 M steps in all for
56.0 M: 252 take over 1% more, and 46 twice as many or more. The worst is again one that failed at its top, 993
steps before and 28,649 after (`--seed 544`). The most that any one takes went from 394,000 to 425,000.

**What is left.**

- *A `let` that takes a value apart*, `let (a, b) := wrong`, and the arms of a `match` on a wrong value: section 31.
- *The value of a `let` with no type written*, if it isn't a call of a named function: a use of the name says
  nothing.
- *An arm that wasn't run* beside a certain error isn't told, as before, and a line below can now show such an
  error sooner. In one of the 2,000 definitions (`--seed 59`) six mistakes that were told first are told only once
  a `n.nope` below a wrong `let` is mended. With that `let` right, batch 99 leaves out the same six.

## 30. Catches inside catches (28 December 2026)

SW-7643. `num (Fail.toResult (() => …))` as the value of a `let`, in the block of a function given to
another such call, took 4.5 times the steps with each level: 80,154 for one, 39.9 M for five (14 s).

**The cause** is in two parts, each of which multiplies.

- *The same code tried again.* Whether a call in an unfinished row performs is found by elaborating it as a
  plain call and undoing that (`effects::as_plain`). The function given to it is checked in that try, in the
  try of the call around it (`num (…)`), and when the call is run.
- *A row that ends in a row.* The value of `{A | r}` mentions `r` three times. The row of an inner handler
  ends in the row of the one around it, so it was written, compared and computed 3ⁿ times over.

A wrapper whose row is written, `def caught (f: () → {State Nat, Fail} Nat): {State Nat} Result Nat Text`,
has neither, and grew by a constant with each level.

**The change.**

- *Known to be no plain value* (`known_arms::not_plain_once`). A try made inside another try leaves what it
  found, that the code isn't a plain value, for the tries after it. The question is the one of a failed arm:
  the code, everything in scope, what is expected, the rules in force and the proofs waiting. What a try
  notes of the rows of lambdas outlives its undoing, so it is kept with the answer and left again. A try that
  left anything else isn't kept, and neither is one that succeeded.
- *One row* (`rows::flat_row`). A row whose tail is a solved row that ends in another is written as one,
  wherever a row is made, solved, compared or put into a term. The two are equal by computation. A row that
  ends in only one other stays as it was, so the terms of a handler inside one handler don't change.
- *An end computed once* (`unify::solve::rename_row`). A row unknown solved by `{A | ?e}` has the solution
  `(r => {A | r}) ?e`, so that looking at it computes `?e` once, not three times.

**Measured**, steps of `body` (`docs/reviews/SW-7581-probes/seqg.py N nest`):

| Levels | Steps before | after | Nodes of the term before | after |
|---|---:|---:|---:|---:|
| 1 | 80,154 | 67,661 | 2,770 | 2,770 |
| 2 | 400,947 | 282,793 | 8,912 | 8,726 |
| 3 | 1,899,302 | 838,229 | 26,664 | 19,872 |
| 4 | 8,785,508 | 1,845,242 | 79,246 | 28,974 |
| 5 | 39,916,724 | 3,406,498 | 236,318 | 40,718 |
| 6 | 178,743,818 | 5,626,294 | 706,860 | 55,390 |
| 8 | over 60 s | 12,547,304 | | 94,662 |
| 10 | | 23,834,048 | | 149,078 |

They now grow as about the cube of the depth: a level is tried once for each level around it, and its row
is as long as the depth.

**What it costs.** Of 17 examples with handlers, 444 definitions and tests, the steps went from 50.93 M to
50.44 M. 33 of them rose by 4 to 44 steps, at most 0.43%: a row solved by an open one is a function applied.

## 31. A wrong value that is taken apart (29 December 2026)

SW-8949, SW-8950.

**A `let` with a pattern** on a wrong value, `let (a, b) := wrong`, hid every line below it, and **a `match`** on
one hid its arms, whether the wrong code is written there or above (`let x := wrong`, `match x with`). The last
check of section 24 now goes on to them. A guard and a pattern are looked at only where a type is written for
the value, `match (wrong: T) with`: then the whole `match` is checked on an unknown of that type. Else each arm
is checked by itself, and the names of its patterns have no type. In a tuple that is written out,
`let (a, b) := (x, wrong)`, a name for a right part has that part's type.

What the function of a wrong call gives is no type for this, though it is for a plain `let` (section 29). A
first version took it, and said that `k < 3` is wrong in `match xs.take "a" with | k if k < 3 => …`, where
`xs.length` was meant.

What isn't told is what isn't below a wrong line. In addition, only a certain error is told where the right
value could say more of a type that an arm is checked with: where the type expected, or a variable's, mentions a
variable of a value, or a pattern's constructor is of a type with indices. In a proof only
a certain error is told at all, so the look is taken there only if the code behind the mistake has a name that
nothing declares. Taken always, it doubled the steps in which a proof with a wrong `let (there, isIt) := …`
fails (`failed_arm_cost/handler.sw`), for nothing.

**A look that wasn't counted.** The last check has a false fact in scope, so each arm in it seemed impossible,
and whether its arm could be left out was looked into, on steps that no limit around it counts. It isn't now.
A wrong `let` above 20 `let`s with a `match` each took 34.0 M steps to fail, where the right program takes 2.7 M,
and above 40 of them 239 M (10 s).

**Measured** with `wrong-arms --taken-apart 0.5`, 400 definitions of each seed, against batch 125:

| | mistakes | not told, before | after | right lines blamed, before | after |
|---|---|---|---|---|---|
| `--seed 1`, may perform | 907 | 400 | 143 | 2 | 1 |
| `--seed 1`, don't | 820 | 300 | 108 | 0 | 0 |
| `--seed 5001`, may perform | 870 | 364 | 137 | 1 | 1 |
| `--seed 5001`, don't | 811 | 297 | 124 | 0 | 0 |

The line blamed after is the use of a name whose value, `(m, ("a"))`, is right by itself: the generator counts the
value as the mistake. Of 300 definitions without `--taken-apart` (`--seed 9001`) the same are told as before.

**What it costs**, steps of a definition with one mistake, at its top, above lines that are right:

| Lines | right | `let a := wrong`, before | after | `let (a, b) := wrong`, before | after | `match wrong with`, before | after |
|---|---|---|---|---|---|---|---|
| 10 | 163,192 | 126,354 | 73,114 | 1,090 | 98,348 | 1,090 | 49,930 |
| 20 | 2,659,050 | 34,007,384 | 891,934 | 2,090 | 1,136,308 | 2,090 | 816,473 |
| 40 | 16,787,480 | 238,745,644 | 5,596,374 | 4,090 | 6,280,228 | 4,090 | 5,478,033 |

**What is left.** In a proof, a field that a type hasn't got (`n.nope`) is told behind such a value only beside a
name that nothing declares. A name whose type isn't known says nothing where it is used. A guard on a wrong value isn't
looked at, nor is a pattern, unless the value's type is written.

## 32. A chain of steps with a wrong last one (1 January 2027)

SW-9341, from trial 20 (`docs/reviews/SW-9338-trial-20-sheet.md`, finding 1).

A proof that a parser reads something is a chain, `Parse.runsBind … here (Parse.runsBind … here (…))`, one step
for each line of the parser. With its last step wrong, it was refused after 7, 12, 18 and 33 s with 3, 4, 5 and 6
steps; the right proof takes under a second. There were two causes.

**Each way at each level checked all the levels below.** A step is checked with what is expected propagated into
it and without, in place and after its type, and with each `_` taken from the arguments after it
(`holes_by_arguments`), and its last argument is a step again. What failed was kept for lambdas, receivers and
code that performs (`known_arms::failing_once`), but not for a plain call or a `rewrite`. It is now, where one is
given to another call or ends a block (`known_arms::given_once`). For that to be met again:

- A question may have unknowns of any type in it, not types and rows alone: what an argument written `_` stands for
  is one. Two such unknowns are alike if their types, their scopes and what a message may say of them are
  (`cases_failed::OfType`).
- What failed fails too while a call around it is made again for its `_`s, whichever call that is
  (`FailedArm::by_rules`, and section 12 for why).

**A type was read twice at each level of it.** The program is in each step's type, each of its lines inside the
next one's. To solve an unknown with a call `f x`, the call is written as it is, and if `x` can't be written,
unfolded; and `x` is in what it unfolds to, so it was tried again, as was each argument in it. One solution that
mentions a variable out of scope took 281,816 steps to refuse, and six were refused in one comparison. What can't
be written is now noted while one solution is read (`unify::solve::Unwritten`).

**Measured**, steps of the declaration:

| | right | wrong, before | wrong, after |
|---|---|---|---|
| 3 steps | 281,902 | 71,595,307 | 28,919,580 |
| 4 steps | | 119,512,715 | 42,913,396 |
| 6 steps | 1,244,085 | 359,374,475 | 39,959,579 |
| 8 steps | 2,063,199 | | 59,906,064 |
| a last step without its `rewrite`, 3 steps | | 71,451,362 | 53,904,975 |
| the same, 6 steps | | 580,680,567 | 148,685,462 |

Neither part is enough by itself: with 6 steps the first alone takes 173 M and the second alone 273 M. With both
on, each check not made and each call not written was made all the same and compared, over 64 examples and five of
these chains: 4,029 failed again with the same message at the same place, and 2 ran out of steps.

**What is left.** The wrong proof still takes some 30 times the steps of the right one at 6 steps: the whole body
is checked in up to 24 ways (settling, variables, plain or run, and the last check), and what is known is
forgotten between them, as not all that they differ in is compared. A body tried as plain code and then run is
checked against its goal as written and then unfolded, which are two questions. From 10 steps on a factor of
about three for each is left: a comparison reads a stuck program back in full to see the solutions in it
(`unify::calls::afresh`), 297,773 nodes at 10 steps, and the wrong proof takes 210 M.

## 33. A wrong step below pattern `let`s on proofs (1 January 2027)

SW-9358, from trial 21 (`docs/reviews/SW-9352-trial-21-rota.md`), measured after section 32's change and not
mended. One wrong step in the innermost arm of a `match` below seven `let (one, other) := (law _ _).forward given`
lines, in the trial's `Rota.Checked.checkExact`, takes 46.7 s to refuse and 415 M steps; the whole namespace checks
in 13.6 s when the step is right.

- **The body is checked in 18 passes**: settling 8, propositions 4, local retries 4, further 2 and both branches 1
  count them, some inside others.
- **In each pass the innermost arm is checked about 8 times.** A pattern `let` on a proof is checked with its names
  as the parts of the proof, and where what is below fails, again as a `match` (`patlet::check_let`). Each of the
  seven adds one check of all below it, not a doubling, as what failed inside is kept: the headers of the seven
  are read 18, 36, 54, 73, 92, 111 and 130 times.
- **The failed arm itself is mostly not kept**: three of its places "left more than its error" or "left a note".

**What a mend would be.** To leave out the second way, it must be known that the error has nothing to do with how
the names are bound. An error that mentions none of them, in a term whose types mention none, is such a one; "known
to fail" says it today only where the arm left nothing but its error. That is the place to start: what the three
places left, and whether it can be compared as the error is. Leaving the second way out by the error's kind alone
could refuse proofs that are accepted today.

## 34. A wrong step below two pattern `let`s, in a proof about a parser (2 January 2027)

SW-9398, from trial 23 (`docs/reviews/SW-9394-probes/`): a step that states a parser with a call inside an
expression, `Lit (Number (-item().toInt))`, where the parser names it by a `let`. It took 75 to 79 s to refuse, and
the error was told two lines above the mistake. The place is mended (`undo::keep_found_too`); the time isn't.

Cut down to one file without the project: 199 M steps and 18 s to refuse, 0.41 M when the step is right. With no
pattern `let` above it, it takes 5 s.

- **The body is checked in 16 passes**, each of about 12 M steps: the first, settling, variables, further and the
  last check, each of them doubled by those after it, and in half of them as plain code and then run.
- **In each pass the step is checked many times.** In all: `propagate_failed` 364, `holes_by_arguments` 290,
  `unfold_path` 32, `match_named` 16, `pure_first` 8. None rescues anything. In the trial's own file `unfold_path`
  is 140, `match_named` 54 and `propagate_failed` over 1,000.
- **Where the time goes**, by a sampling profile, each with what it calls: comparing types 47%, making the errors
  of comparisons that fail 31% (of it their words 21%), and looking for another law to suggest 17%
  (`sibling_law`, run for each failure at the same call). The last two are made for errors that nobody reads, as
  another way is tried after each.

**What could be done.** Making the words of an error only once it is told would take away about a third, and
so would not bring this to 15 s. The rest is the number of passes, as in sections 32 and 33, and no one retry
stands out. So nothing is built for it here.

## 35. Failures below pattern `let`s, and in recursive theorems (2 January 2027)

SW-9405, SW-9382 and SW-9381. Section 34 asks for words made only once they are told. The trace of trial 23's slow
refusal shows why they are made so often: 4,934 mismatches are worded, the same one up to 400 times, and no failure is
ever known to fail. 3,818 times its context couldn't be compared, and 1,799 times it had left a note. So the mend is to
know the failure, which leaves out its check, its words and its search together, and counts the steps left out.

- **The context had an unknown or a new definition in it.** Below `let (inner, last, …) := mapSplit .value …` the types
  as written have `.value` still unknown. Such unknowns are compared as the question's are, and a definition made since
  the check began has to be the very same one (`known_arms::Made`).
- **An equation was wanted.** That a `match` above is to be checked again with its equation is compared, and noted again.
- **`decreasing`** kept every failure from being kept. Nothing in it differs between two ways.

| Refused | steps before | after |
|---|---|---|
| trial 23's step, in one file | 835,056,476 | 564,308,753 |
| the same in its project | 835,056,120 | 564,308,397 |
| `failed_arm_cost/below_lets.sw` | 504,232,074 | 172,666,426 |
| the same with `decreasing` | 217,226,865 | 63,331,808 |
| `Rota.Checked.checkExact`, a wrong law | 370,374,319 | 148,401,851 |
| `Sheet.Proofs.visitProgress`, a wrong field | 19,383,076 | 13,400,962 |
| `Aoc.Common.Proofs.searchDistinct`, a wrong last step | 24,091,746 | 3,989,388 |
| `Pages.Spec.namesDiffer`, a pair the wrong way round | 2,145,120 | 1,644,683 |
| `Rota.Adding.allowedMore`, a law left out | 335,945 | 335,945 |

**Not built: words made later.** What an error says is read from state that is undone with the check, and the error that
is told may come from any of the passes, each with rules of its own, so making it again takes a run for each of them.

**What is left.** In the first pass over `below_lets.sw` no failure is kept still: its context has an unknown that
can't be compared. It isn't known which, nor why; perhaps one that a `match` above watches
(`MetaStore::watch`), whose looks would have to be noted again: section 36 has the answer. Between passes failures are forgotten, as before.

## 36. What kept trial 23's failures from being known (2 January 2027)

SW-9419. The trace now says which unknown a context has that can't be compared, where it was made and why, and how
many steps each check of the body took (`docs/testing.md`, "To see whether a probe retries"). It gave two causes:

- **A `match` still to be lifted.** In `let (inner, last, …) := mapSplit .value others e.tokens [Key ")"] cases` the
  `cases` makes a `match` of its own, to show that the tails of two equal lists are equal. Until the body is checked
  and the `match` lifted, a frozen unknown stands for it, and it is in what the `let` takes apart. In
  `below_lets.sw` 333 failures were refused for that, in the first pass and the first of `last_check`, and 144 with
  `decreasing`. It is now compared by what it stands for (`cases_failed::ToLift`): unification never solves it, and a
  check reads only its body, its goal and what it passes. A `match` that gives a proposition is still refused, since
  a test may be decided by its arms, in their context.
- **A note of a lambda's row.** In the project 1,864 failures were not kept since they had noted what the row of a
  lambda in them lacked, which the code around reads. `not_plain_once` keeps such notes and leaves them again
  (`LambdaRowsLeft`); now every kind of failure does. One of a row that ends in an unknown still isn't kept, as that
  is another the next time. `below_lets.sw` has no such note, so the two causes only showed one after the other.

| Refused | steps before | the `match` | and the notes |
|---|---|---|---|
| trial 23's step in its project | 564,308,397 | 528,567,086 | 162,168,255 |
| `failed_arm_cost/below_lets.sw` | 172,666,753 | 140,923,261 | 140,923,261 |
| the same with `decreasing` | 63,331,808 | 48,701,000 | 48,701,000 |

The others of section 35's table don't move: a wrong step put into `Rota.Checked.checkExact`, `Sheet.Proofs.visitProgress`
or `Aoc.Common.Proofs.searchDistinct` takes the same steps as before (577,691,064, 482,124 and 1,820,255; each is a
mistake of its own, not section 35's, which weren't kept). In
`checkExact` no context is refused for an unknown; 705 failures aren't kept for having left a note, and 192 for having
left more than their error.

**Of what SW-9405 added**, numbering unknowns in more forms of terms matters now: without it all 333 contexts of
`below_lets.sw` are refused again, and it takes 172,696,216 steps. Asking whether one of a question's own unknowns is
watched, and not whether any is, changed nothing in any of these, so it is taken out.

**What is left** is the whole passes. Trial 23's body is checked 18 times, with 29 to 50 failures known in each.

| Pass over the body | steps, first as it is, then with the looks of `last_check` |
|---|---|
| the first | 5,882,632 and 11,553,830 |
| `local_retries` | 5,633,691 and 11,292,669 |
| `settle_body` | 6,555,472 and 11,911,427 |
| `variables_body` | 5,623,431 and 11,293,949 |
| `settle_body` inside that | 6,545,030 and 11,912,707 |
| `checked_further` | 6,023,214 and 11,683,689 |
| `settle_body` inside that | 6,961,416 and 12,318,993 |
| `variables_body` inside that | 6,012,954 and 11,684,969 |
| `settle_body` inside both | 6,950,974 and 12,320,273 |

No comparing helps with these: failures are forgotten between passes, since each follows other rules or has helpers
the one before had not. What would help is to know before a pass that its rule asks for nothing in this body, as
`propositions_retried` does (SW-8883): where `settle_body` has nothing to settle that the first pass hadn't, and
`checked_further` no tactic that had more to try, the pass can only fail again. Here every pass of
these two kinds ended with the error of the one before it, and together they take 111 M of the 162 M steps. Whether
the bodies that they do rescue can all be told from such a one isn't known.

**The two tickets beside it.** With `decreasing`, the mistake was told as a bare "type mismatch" two lines too early
(SW-9420). The error found further on had survived every retry, but a group with `decreasing` reported the raw
error, without asking what is told instead, and so did a partial definition. All three now report a failed body in one
place (`report_failed_body`).

`cases` on a map made by 9 to 12 inserts read a proof of 2 M steps again for each automatic argument, as the answer
"has nothing to do with it" was kept only for a type that came out large, and this read was cut short and came out
small (SW-9421). What took long to read is kept too: 9 inserts take 10.2 M steps, where they took 16.2 M. Exactly 8
still run out: see the ticket.

## 37. Which bodies the whole passes rescue, and what is kept between them (2 January 2027)

SW-9426, and SW-9358 with it. First a count, with the compiler of section 36: 2,083 examples (`examples/accept`,
`extract`, `soundness` and `goals`, and the guide's), each checked alone, of which 1,886 check and the others are refused
or have open goals; and the 87 namespaces of eight projects that were written as trials, which all check.

| Pass | examples: made | rescued the body | trials: made | rescued |
|---|---|---|---|---|
| `settle_body` | 17 | 5 | 0 | 0 |
| `variables_body` | 1 | 1 | 0 | 0 |
| `checked_further` | 328 | 295 | 3 | 0 |
| `propositions_body` | 16 | 12 | 0 | 0 |

**No pass is skipped.** Neither kind can be told beforehand from one that will fail:

- `checked_further` depends on what the first check noted. Where a tactic had more to try, the second check rescued 255
  of 260 bodies, 233 of them with the error on that tactic's line. Where only a call was noted that can't be judged
  before it is elaborated, it rescued 40 of 68. Both wrong steps here are of that second kind, and nothing that is noted
  tells them from those 40.
- `settle_body` rescued five bodies, each at a call whose type argument was wrongly taken from what was expected
  (`Ph Char` for `Nat`, where `Ph` ignores its type). In four the trace has that call as failed, and in one as undone. Of
  the twelve that failed again, all have a call that failed too. Trial 23's mistake is inside such calls.
  Whether a type argument could have been another is known only once its call is checked without it.

**What is done instead.** A pass without a rule does the same as the one before it wherever that rule had nothing to do.
So failures are now kept from a pass to the one that leaves out settling, or variables checked first
(`known_arms.rs`, `AskedRules`). One is known there only if no call in it was given a type argument, or had its variables
checked first, also in what was undone. And the two passes must begin alike: as many helpers admitted, the same rows, the
same test facts allowed (`BeginsWith`), and no try of `cases` that may have been cut short by the steps of others. The
pass is still made, so a body it would rescue is rescued.

**The facts that were built.** In trial 21's rota 686 failures weren't kept since a test fact had been built in them
(`builds.made`), which a note beside an error inside one tells of. That is the note SW-9358 asks for. They are kept now,
and the fact is noted again where the failure is known; so are 960 failures of the `match` around the mistake, which were
refused for the same note under another name ("it left more than its error"), all but 192. By itself this is no gain in the rota:
with the first half of it alone the step took 427 M, more than before, as comparing costs too. It pays where a pass may
know the failures of the last one.

| Refused | steps before | after |
|---|---|---|
| trial 23's step in its project (`SW-9394-probes/slow-refusal.sw.txt`) | 171,861,547 | 116,513,220 |
| trial 21's in the rota (`SW-9352-probes/slow-wrong-step.patch`) | 415,381,536 | 359,173,735 |
| `failed_arm_cost/below_lets.sw` | 147,233,943 | 98,178,080 |
| the same with `decreasing` | 52,158,146 | 35,950,487 |
| the same with the parser run inside a call | 151,687,650 | 100,773,590 |
| eight facts built inside each other (`SW-9426-probes/built-facts.sw`) | 1,376,999 | 1,025,973 |
| the same put right, which checks | 1,124,186 | 775,575 |

What both compilers say was compared for every example in `reject`, `accept` and `goals` where the changed one
knew a failure or checked a body again without one of the two rules (87 of some 3,800), and for the two projects above: the
same to the letter, but for the progress notes. The trials' 87 namespaces check, with the same passes made.

The steps of known failures aren't in these. The numbers before are some 5% higher than section 36's for the same
programs; why wasn't looked into.

**What is left.** Trial 23's passes that leave out variables take 2 to 3.5 M steps, where they took 6 to 12.8 M. Those
that leave out settling alone hardly move (7.2 to 7.0 M, 12.8 to 11.8 M), as the mistake is inside a settled call. In the rota each pass
without settling takes 11.5 M, where it took 15 to 29 M, and finds the `match` with the mistake known all eight times it
comes to it: what it takes is the right parts of the theorem before that `match`, about 1.4 M for each of the eight
ways around it. The other passes there take 17 to 31 M, 2 to 4 M more than they did, for the comparing. Four of them are
`propositions_body`, 99 M in all. The same could be done for that rule, which has more places where it acts; and
`checked_further` changes what a tactic may do at any place, so nothing is kept for it.

## 38. A wrong step below `if`s (2 January 2027)

SW-9449. Trial 26's step stands below three `match`es, and below `if`s that have nothing to do with it. Each of those made it
dearer by a factor:

| `if`s above | steps before | after |
|---|---|---|
| none | 1,300,753 | 1,206,100 |
| 2 | 3,808,257 | 2,468,252 |
| 4 | 17,554,576 | 2,958,718 |
| 5 (`SW-9442-probes/SlowWrongStep.sw`) | 50,004,765 | 3,235,546 |
| 7 | not done in 60 s | 4,674,755 |
| 4, their other arms proofs and not `?` | 18,285,079 | 3,320,613 |

**The cause.** Whether the body performs can't be told before its last step is known, so each `if` and `match` around it is
tried as plain calls and then run (`pure_first`), and the two ways of an unnamed test make that three or more checks of all
below. Such a failure is kept since SW-8841, and given wherever the same is asked again, but only if it left nothing
beside its error, as the last check's helpers are admitted for the next. The innermost `match` here is to be lifted, so
in the first check every failure around it had left a helper: 680 with four `if`s, 320 more for a goal of a `?`. That check
took 14.3 M of the 17.6 M steps. Those after it, with the helper admitted, took 0.75 to 0.85 M each.

**The mend.** What is tried as plain calls leaves no helper and no goal if it fails, whatever was in it: all is undone, and
only its errors are used. So inside such a try (`known_arms::leaving_nothing`) a failure that left helpers or goals is kept
too, and given there; where it is asked outside one, it is checked in full as before. Code that asks whether a failure
drafted a helper is still told so (`Attempt::known_drafted`), since some take another way by it. No try is left out that
hadn't failed in the same context.

**What isn't counted in steps.** Each `.left` on an equation looked through every name of the library for an alias's
function of that name (`dot::alias_fits`): with seven `if`s the check took 5.8 s, of which that was some 4 s. It now looks at
a name's end first, and the check takes 1.8 s; with five, 0.67 s, where it took 6.2 s before any of this.

**What is left.** With seven `if`s 421 failures still aren't kept as "an automatic argument can't be compared", and are
checked again. Which of that note's causes it is wasn't looked at: more than 16 of them waiting outside (`MOST_WAITING`),
or one whose goal can't be read. And the whole passes are made as before (section 37).

## 39. A wrong arm above a loop of writes, and a theorem where a number goes (2 January 2027)

SW-9470 and SW-9471, from trial 28's service (`docs/reviews/SW-9469-loans`, its mistakes in `SW-9469-probes`). All
measured with `STITCHWORT_JOBS=2` and the retries traced; steps are of one check of the theorem's body, its passes added.

| Program | right | wrong, before | wrong, after |
|---|---|---|---|
| `2-six-loans.patch` (`borrowedKeeps`) | 48 M | 2,030 M | 469 M |
| `2-wrong-leaf.patch` (`returnedRefuses`) | 18 M | 165 M | 39 M |
| `failed_arm_cost/below_test.sw`, the test changed | 3.8 M | 25.4 M | 17.0 M |
| the same, its first arm wrong | 3.8 M | 23.0 M | 6.1 M |

**The causes**, the largest first.

1. *Each way a `match` is made checks all its arms.* Where the goal is a program's run, a `match` is made with its goal
   folded, then computed, and again with the partial unfold off, and all but the last of these are undone if they fail.
   The wrong arm was known from the first on (section 11's memo), but the right ones beside it were checked each time:
   fourteen times in the wrong leaf, about five in each pass of the other.
2. *Nine passes over the body, none of which helped.* Three in the first check (as it is, without variables checked
   first, without settling), and the same three twice in the further check, the second time for its propositions. The
   wrong arm had asked nothing of either
   rule. Right arms beside it had, so the failure of the whole `match` wasn't known in the pass without the rule
   (section 37's condition), and the passes were made since *something* in the body had asked.
3. *The namespace is checked twice.* A worker checks it while others are still being proved, its failure is thrown away,
   and the check that reports makes it again. The seconds are twice what the steps say. Not changed: see below.

**The mend.** In a way that is undone if it fails, a `match` stops at its first branch that fails (`others_unread`): the way
after it checks them all, and no one reads what this one says of them. An arm that failed having asked nothing of a rule
fails without the rule too, and its `match` with it, whatever the other arms asked; so the `match` counts as having asked
nothing (`known_arms::walked`), unless an arm before it solved an unknown from outside. And where nothing a body failed
for asked anything of a rule, the pass without it isn't made (`KnownArms::fails_without`). All three only leave out what
would fail again. Three passes are left of the nine: 199 M, 198 M and 72 M steps. The right proofs' steps are the same to
within 0.1%.

**What was tried and dropped.** Giving a failure that left other errors beside it in the last way too: the first
failures have no wording about what is in the goal (`near.rs` leaves it out in a way that is undone), so the refusal told
twelve errors and not one; kept with the wording they cost more than they saved (472 M a pass). And doing the top
namespace last among the workers: it begins while others run, so it was still made twice.

**A theorem where a number goes** (SW-9471). `Nat.leTrans (proof) (proof)` without its three numbers checked the first proof
as a `Nat`. A `cases` in it had a goal with an unknown, and took its whole budget of 20 M steps in each of some sixty
ways; the error was that budget, at a `cases` that is right. A theorem gives a proof whatever its arguments are, so a call
of one where a data type is wanted is now refused before its arguments are looked at, with the parameters left out named.

**In seconds**, untraced, the library's checks cached: the six loans 72 (trial 28: 537; the right one 12), the wrong leaf 4
(24), the three numbers left out 1 (58).

**What is left.** The six loans' first check still makes the pass without variables checked first, 198 M of the 469 M.
Nothing that failed had asked the rule. But the first pass met a call that can't be judged before it is elaborated
(`Checks::met_unjudged`) on its way, and the next begins knowing that, which may change a type: so it isn't the same check
without the rule, and is made. Its right arms are all checked again, since its errors are the ones reported. The worker's failure could be handed to the check
that reports, which would halve the seconds of any refusal in a namespace that others don't wait for. And each `match`
still looks for its subject in the goal once for each way.
