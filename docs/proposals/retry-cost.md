# One error in a chain of held calls costs O(k³) (SW-7220)

**Status:** design note, 18 December 2026 (SW-7220, an Opus paper lane).
Nothing is built. Read against `main` at `5fe845751`, after SW-1904's split
of `check.rs` into `crates/elab/src/check/`. The question in §6 is Matt's.
A sibling of [error-retry-cost.md](error-retry-cost.md) (SW-6291), whose
memo of failures (§4 (b) there) is option 2 here.

Claims are marked **[measured]** (main's release binary, `check
--no-project-cache --timings`, `STITCHWORT_JOBS=2`, `nice -n 15`, on the
probes below), **[read]** (in the code or commit named) or
**[estimated]**.

## In plain words

**The problem.** A `Parse.readsThen` proof is a chain of nested calls, one
per step of the parser. When one of them is wrong, checking the proof takes
seconds instead of milliseconds, and the time grows with the cube of the
chain's length: a 7-step proof with one wrong lemma name in its innermost
step costs 190 million evaluation steps (17 s of CPU), where the correct
proof costs 234 thousand [measured]. The message is right; it is just
found many times over. The editor waits that long on every keystroke while
the error is on screen.

**The change recommended.** Stop retrying a call "the ordinary way" when
its failure came from inside one of its own lambda arguments: the call
inside that lambda has already been tried both ways, and today the retry's
own error is thrown away in exactly that case, so it only runs in the hope
of succeeding. Separately, report a `_` written for `readsThen`'s first
lemma at once, since it can never be worked out.

**What it should do.** The 7-step error drops to roughly the cost of the
correct proof plus the error's own cost: about 50 to 100 times faster
[estimated], with every message unchanged [read]. The all-`_` chain (21 s
today) fails in milliseconds with a message that points at the `_`. The
first change can, in principle, refuse a program accepted today (§4,
option 5), so it waits for a count over the corpus and Matt's answer.

## 1. The problem

### 1.1 Measurements

Probes (a project; in the lane's scratch folder, `p/src/Probe/`):
`CB<k>` is a `k`-step chain of `Parse.readsThen (Parse.readsChar 'a')`
ending in `Parse.readsDone 0 Trivial`, which doesn't prove the spec; `CG<k>`
is the same chain with a correct last step. `E1` is AoC 2020 day 2's
7-step line proof (`Good`) with `lowDigits` replaced by `highDigits` in the
innermost body. `U4` is `Good` with every first lemma written `_`.

| Probe | k | Outcome | Steps | CPU |
|---|---|---|---|---|
| CG5 | 5 | checks | 102,360 | 7 ms |
| CB3 | 3 | error in innermost step | 1,009,882 | 0.29 s |
| CB5 | 5 | error in innermost step | 5,011,485 | 1.3 s |
| CB7 | 7 | error in innermost step | 14,284,342 | 3.7 s |
| Good | 7 | checks | 234,443 | 40 ms |
| E1 | 7 | `E-TYPE-MISMATCH` at the innermost `Both highDigits` | 190,195,798 | 17 s user (31 s wall on a loaded machine) |
| U4 | 7 | `E-REWRITE-RULE` deep inside, after 397M steps (SW-7220's first lane) | ~397,000,000 | 21 s |

CB fits 41,000 · k³ steps closely (37k, 40k, 42k per k³ at k = 3, 5, 7);
correct chains are linear, about 20,000 steps a step [measured]. The first
lane counted the innermost body's checks for k = 2..6: 6, 10, 15, 21, 28,
which is (k+1)(k+2)/2 [measured there].

### 1.2 Mechanism

All in `crates/elab/src/check/compare.rs` [read]:

1. `propagate` asks `propagation_plan` for a plan. For `readsThen`, whose
   result type `ReadsIn ?inv (() => ?j (?p ())) ?spec` applies one unknown
   to another (`applies_unknown`), the plan sets `applies` and returns none,
   so `propagate` calls `fallback_holding_lambdas`.
2. `fallback_holding_lambdas` takes a snapshot and tries the **held**
   order: `infer_expecting(…, hold_lambdas = true)` checks the first lemma
   (comparing it by the two calls' arguments first, `by_arguments_first` in
   `apply.rs`), compares the call's type with the goal, and only then
   checks the lambda, against a type with `?p` and `?j` known. The lambda's
   body is the next `readsThen`, which does the same.
3. If the held order fails, it restores the snapshot, raises
   `Decl::no_holding`, and elaborates the call again the **ordinary** way
   (`propagate` again, then `fallback_inferred`), with no call inside
   holding its lambdas. That path has its own retries (`propagate_failed`,
   `after_arguments_failed`), each of which can elaborate the call once
   more.
4. Of the two errors, it returns the ordinary one only when the held error
   is about the whole call (`about_whole`); otherwise the held one.

An error in the innermost step makes step k's held order fail; step k
retries the ordinary way and fails. Step k−1's held order then fails too
(its lambda failed), and it retries the ordinary way, which elaborates
steps k−1 and k again, ordinarily. Step i's retry re-elaborates steps i..k,
so the innermost body is checked about k²/2 times. And each ordinary
retry compares the call's type with the goal before the first lemma has
fixed `?p` — the many-solution problem the held order exists to avoid,
solved by unfolding the goal's parser — which costs in proportion to the
parser left, so the steps grow as k³.

The point that makes this cheap to fix: in step 4, when the held error is
**not** about the whole call (here, it is inside the lambda at every
level), the ordinary order's error is discarded. Of the k retries in E1,
every one runs only in case the ordinary order succeeds.

The held fallback isn't one of the sites `crates/elab/src/retries.rs`
counts (SW-6293), so `STITCHWORT_RETRY_METRICS` doesn't see it [read].

## 2. Why the retry exists

Added in `0bc8e177f` (SW-3561's review), one commit after the held order
itself (`fd79bb763`), for two jobs [read]:

- **Acceptance (review finding F1).** The held order is a heuristic about
  which unknowns the goal comparison should see. The first version held
  the lambdas of any call with an unknown applied to a non-variable, so
  lemmas with an implicit predicate (`atZero: holds 0` from `∀ k => holds
  k`) met `?holds 0` before their lambda had fixed `holds`, and failed
  where the ordinary order checks them. Two fixes went in together:
  `applies_unknown` was narrowed to the `?j (?p ())` shape, and the
  fallback was added as a guarantee that "the rule never rejects a call the
  ordinary order accepts". `examples/accept/implicit-predicate-from-lambda.sw`
  pins F1's probes; after the narrowing those calls don't hold at all, so
  the example doesn't exercise the fallback [read]. **No program in the
  repository is known to need the fallback to succeed**; nobody has
  counted.
- **The message (F2).** A wrong first lemma (`Parse.readsMark` where the
  goal's parser starts with `Parse.nat ()`) fails the held order at the
  whole call, with `?j` unknown and `[j := …]` advice. The ordinary order
  blames the lemma itself. `examples/reject/reads-then-wrong-first.sw`
  pins that message. This job needs the retry only when the held error is
  about the whole call, and such failures happen before the lambdas are
  checked, so the retry there re-elaborates no nested chain.

When can the ordinary order succeed after the held one failed inside a
lambda? Only if its goal comparison solves the call's unknowns differently
(a different, convertible `?j` or `?p`) and the lambda's body checks
against that type but not the held one. That is possible: `rewrite` counts
occurrences syntactically, and an implicit predicate fixed by a lambda in
place is F1's shape. For `readsThen` itself it needs a first lemma that
checks under both solutions and a body sensitive to the spelling of `j`;
I could not construct one, and none is known [estimated].

## 3. What a fix must keep

- Every message as today, including reads-then-wrong-first's.
- Every elaborated term (hashes) of programs that check.
- Acceptance: any program refused that is accepted today is Matt's call.

## 4. The options

Steps below use the CB fit: today ≈ c·k³/6 with c ≈ 246,000 steps per
ordinary comparison per remaining step; one ordinary pass ≈ c·k²/2; the
held pass alone ≈ a correct chain [estimated from §1.1].

### (1) One ordinary retry, from the outermost failing call only

A held call inside the lambda of another held call doesn't retry; it fails
with its held error, and the outermost one retries the whole chain the
ordinary way.

- **Cost of the change:** small (a counter like `no_holding`, read in
  `fallback_holding_lambdas`).
- **Speed:** one held pass plus one ordinary pass: the innermost body is
  checked twice, not k²/2 times, but the ordinary pass still makes every
  level's expensive comparison: O(k²). CB7 14.3M → about 6M steps (2.4×);
  E1 perhaps 5-10×, as its innermost body is the costly part [estimated].
- **Acceptance:** can refuse a program accepted today: one whose outer step
  needs the held order (examples/accept/reads-then-finds-split.sw's
  `readsAfterMark`, where the ordinary order splits `afterMark` wrongly)
  and whose lambda contains a call that only the ordinary order checks.
  Today that inner call falls back by itself, under the outer's held
  solution; under (1) the whole chain goes ordinary and the outer step
  fails. No such inner call is known (§2).
- **Messages:** an inner wrong-first-lemma error would lose F2's message
  unless whole-call failures still retry where they happen. Worse than (5)
  on every count.

### (2) Remember failures

error-retry-cost.md §4 (b): a per-declaration map from (expression,
modes, zonked expected type, zonked context, no unsolved metavariable in
them) to the error, consulted at each memoised site, with replay of side
counters and a shadow mode (`STITCHWORT_SHADOW_RETRY`) to catch false
hits. D4011 was taken as the orchestrator's call; the memo isn't built.

- **Soundness of the key here:** the modes must include every `Decl`
  counter the path reads (`no_holding`, `no_propagation`,
  `no_hole_propagation`, `no_argument_propagation`,
  `no_variable_propagation`, `holes_by_arguments`, `in_place_trial`): the
  held and ordinary attempts of one call differ only in these. Elaboration
  is a function of the key only if nothing outside it is read: the
  postponement queue is the leak (a woken outside problem makes the
  failure depend on outer state), so a failure that resumed an outside
  item isn't recorded, as §4 (b) there says. Error notes naming unknowns
  (`_first`) are derived from parameter names, not counters, so a replayed
  error reads the same [read].
- **Where it hits:** step i's ordinary retry reaches step i+1 in ordinary
  mode with `no_holding` raised, exactly as step i+1's own retry did. It
  hits if step i's ordinary comparison gives the lambda the same type,
  syntactically, as the held order did. That is uncertain: the held order
  takes `?p` from the lemma, the ordinary one from unfolding the goal, and
  `901c67a53` changed hashes for that reason. The lambda's type mentions
  `j`, `first`, `spec` and `inv` but not `p`, so it may well hit; the lane
  measures it before relying on it.
- **Speed:** even with every hit, each level's ordinary comparison runs
  once: O(k²), like (1). CB7 → about 6M (2.4×) [estimated]. Its value is
  wider: it covers SW-6291's retries too.
- **Acceptance:** unchanged, by construction, checked by the shadow mode.

### (3) A cheaper ordinary comparison per level

Make the ordinary order's comparison of `readsThen`'s type with the goal
cheaper, e.g. by trying the comparison by the two calls' arguments before
unfolding. The first lane estimated about 7× on U4.

- **Speed:** a constant factor; still O(k³).
- **Acceptance and hashes:** if it changes which solution the comparison
  finds, it changes elaborated terms of programs that check today, and in
  principle what checks. Not a fix for the shape; a possible later
  optimisation of the ordinary path on its own merits.

### (4) Report a `_` first lemma at once

`readsThen`'s `readsFirst` is a proof, and a proof written `_` is never
worked out (D641: unification only fills what the rest fixes, and no
later parameter type nor the result of `readsThen` mentions `readsFirst`)
[read, `Reads.sw` 711]. Probe `HT` (a correct 2-step chain with `_` as
the first lemma) ends in `E-UNSOLVED: can't work out the proof written
\`_\``, pointing at the `_` and naming `readsFirst` [measured]. U4 instead
reports an unrelated `E-REWRITE-RULE` deep in the body, after 21 s.

General form: a `_` written for an explicit proof parameter that no later
parameter type and not the result type mentions is a certain
`E-UNSOLVED`. Report it as soon as the call is elaborated, as an error no
enclosing retry re-elaborates (each fallback passes it through, as it does
fatal errors, since no order can solve it).

- **Cost:** small: the test reads the callee's signature; the error is the
  one `E-UNSOLVED` already gives.
- **Speed:** U4 from 21 s to milliseconds [estimated]. E1 and CB
  unchanged.
- **Acceptance:** refuses nothing accepted today: every such declaration
  already fails. **Messages:** U4-shaped mistakes get `E-UNSOLVED` at the
  `_` (with its existing "write `?` here" note) instead of whatever the
  body trips on first. A better message; the orchestrator's call.

### (5) Don't retry a failure inside a held lambda (recommended, after a count)

In `fallback_holding_lambdas`, retry the ordinary way only when the held
error is not inside one of the call's held lambda arguments (by span, as
`inside_argument` does for `propagate_failed`). Failures in the goal
comparison or in the first lemma retry as today.

- **Cost:** a few lines.
- **Speed:** no ordinary pass on the error path: the held pass plus the
  innermost error's own cost. CB7 14.3M → about 0.2M steps (~70×); E1
  190M → a few million (perhaps 50-100×, its innermost body's error path
  having retries of its own) [estimated]. Programs that check: unchanged.
- **Messages:** unchanged. When the held error is inside a lambda it isn't
  about the whole call, so today's step 4 already returns it whenever the
  ordinary order fails [read].
- **Terms:** unchanged for programs that check (the held order's result,
  as today).
- **Acceptance:** can refuse a program accepted today: one whose held
  order fails inside a lambda and whose ordinary order, solving the call's
  unknowns differently, checks (§2). No such program is known.
  Concretely it would need an F1-shaped predicate in a call that
  `applies_unknown` still holds, or a `readsThen` body (with `rewrite`)
  that checks only under the ordinary order's spelling of `j`.
- **Measure first:** add the held fallback to `retries.rs` as a site
  (`held_lambdas`), split by where the held error was (whole call, first
  lemma, inside a lambda), counting fires and rescues; run it over std,
  the examples, AoC, the roguelike and `tools/fmt` on Overmind. Zero
  inside-a-lambda rescues is the evidence for (5).

### Considered and folded in

- **Retry the failing inner call only.** That is what the innermost call's
  own fallback already does, under the outer call's held solution; the
  cost is the outer retries. Doing only that is (5).
- **Skip the retry when the ordinary order would give the lambda the same
  type.** Knowing that needs the ordinary comparison, the expensive part,
  so it lands at O(k²) like (2), of which it is a one-entry case.

### Side by side

| Option | Error path, k = 7 (CB) | Messages | Can refuse a program accepted today |
|---|---|---|---|
| (1) outermost retry | ~2.4× | can regress F2 | yes (mixed held/ordinary chains) |
| (2) memo | ~2.4× here, more elsewhere | same | no (shadow-checked) |
| (3) cheaper comparison | constant | same | in principle, and hashes change |
| (4) `_` first lemma | U4 only, ~1000× | better at the `_` | no |
| (5) no retry inside a lambda | ~70× | same | in principle; none known |

## 5. Recommendation

1. **(4) now** (a Sonnet lane): no acceptance change, fixes the worst case
   seen (U4) and its misleading message.
2. **Count** the held fallback as a `retries.rs` site with the three-way
   split (part of the same lane, or a separate small one), and run the
   corpus sweep on Overmind.
3. **(5) if the sweep finds no inside-a-lambda rescue**, subject to Q1. If
   it finds one, the rescued program goes into an example, and the
   fallback stays until that program checks without it; meanwhile (2),
   already the plan for SW-6291, bounds this case at O(k²).

Not (1): it costs as much as (2) without its guarantee, and as much
acceptance risk as (5) without its speed. Not (3) as a fix.

## 6. Decisions for Matt

- **Q1: If the corpus count shows the ordinary-order retry never rescues a
  `readsThen`-style call whose held check failed inside its lambda, may
  the elaborator stop making that retry, so that a program only it would
  rescue (none known) is refused with the error it gives today? [rec:
  yes]** Messages and terms of every checking program are unchanged; one
  wrong step in a long `readsThen` proof goes from seconds to tens of
  milliseconds. It is a question about what the elaborator accepts, like
  D4012 (archived), so it is his.

Implementation choices (the `_` report's wording, the span test, the
metric's site name) are the orchestrator's.

## 7. Findings worth tickets

- `fallback_holding_lambdas`, `propagate_failed`, `after_arguments_failed`
  and `propagate`'s `by_variables` retry aren't `retries.rs` sites, so
  SW-6293's counts and any sweep miss them.
- `examples/accept/implicit-predicate-from-lambda.sw` no longer exercises
  the fallback it was added for: its calls don't hold since
  `applies_unknown` was narrowed in the same commit. Its header comment
  says so, but nothing pins the fallback's acceptance guarantee.
- U4's message: an all-`_` chain reports `E-REWRITE-RULE` at a `rewrite`
  in the body instead of the unsolved `_` (fixed by (4)).
