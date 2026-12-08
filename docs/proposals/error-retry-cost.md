# One error, re-elaborated at every level (SW-6291)

**Status:** design note, 8 December 2026 (SW-6291, an Opus paper lane,
from SW-6256's diagnosis). Nothing is built. The decisions in
[§8](#8-decisions-for-matt) are Matt's. Read against `main` at `8a63fe5d3`.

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
  see [read]; the attribution needs counters (stage 0, §6).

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

### 2.5 The general shape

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
  (check the one `tools/fmt` namespace they live in).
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
- **D4012: If stage 0 finds that a retry rescues no program in std,
  examples, AoC, the roguelike and `tools/fmt` (for `pure_first`: running
  an expression after the plain way failed), may a later lane remove it,
  so that a program only that retry would rescue is refused with today's
  error? Each rescue stage 0 does find would first be made to check
  without the retry. [rec: yes]** That is the end state of §6: fewer ways
  to elaborate the same code, each one tested. It changes what checks
  only for programs not in the corpus, which is why it is yours.
- **D4013: Add a per-declaration cap on retries (option e) as a backstop,
  so that a program needing more retries than the cap fails? [rec: no]**
  Revisit only if the memo's hit rate turns out poor on real errors.

## 9. Findings worth tickets

- The top-level body of `searchDistinct` is elaborated 15 times on the
  error path before any nesting [measured]; which retries do it is
  stage 0's first question.
- SW-6256's attribution to `unfold_path::retried` doesn't hold for this
  repro: it fired 0 times inside `searchDistinct` [measured]. The ticket
  title of SW-6291 names it; the fix is the same either way.
