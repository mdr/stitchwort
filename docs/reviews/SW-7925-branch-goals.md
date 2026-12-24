# SW-7925, SW-7926, SW-7927: goals past an `if` taken to its branch (review)

Branch `lane/SW-7925`, commits e81ab28574, baa0274f2c, a69bcd2410, against 688f6abd89.
Baseline compiler: `ver-batch28/stitchwort`; changed compiler: `lane-7925r/new`; both with the
lane's std. Review by programs, 24 Dec 2026. Probes: `SW-7925-probe-*.sw.txt`
beside this file.

**A program accepted before is refused now** (finding 1). It was accepted with a warning that
told the user to delete the rule in question, and nothing in std, aoc, games, tools or examples
has the shape (231 `rewrite repeatedly` lists searched, rule lists over several lines included;
the only one with a `rewrite` inside a rule is the lane's new example).

## Verdict: merge, with follow-ups

No false statement, wrong branch or misleading display found. One accepted program is refused
(1), a failing proof can take exponentially longer to fail (2), and three messages or docs
could be better (3 to 5).

## Findings

### 1. A rule that used to fail quietly now applies and derails `rewrite repeatedly` (b)

```
type Span = { low: Nat, high: Nat, ok: low ≤ high }
def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem t1 ∀ (low high n: Nat)
    (ok: low ≤ high) (f: Nat → Nat)
    (e: Span.read low high = Some { low, high, ok } → f n = f (n + 1))
    (g: f n = 0):
    f n = 0 :=
  rewrite repeatedly [e (rewrite ok), g]
```

Before: accepted, with `[L-REWRITE-UNUSED] Warning: `e …` never applied ... the goal never had
a place this rewrites ... take it out of the list` (untrue: the rule's own proof had failed).

Now:

```
[E-REWRITE-REPEATEDLY] Error: `rewrite repeatedly` left a goal it can't close
 Note 1: what is left: `f (Succ n) = 0`, which computes to `f (n + 1) = 0`
 Note 2: the rules applied: `e …` (1×)
 Note 3: never found in the goal: `g`
```

The new behaviour is what the source says, and the new message is accurate. With the rules in
the other order (`[g, e (rewrite ok)]`) both compilers accept, with the same warning. A pair of
rules that could loop (`e (rewrite ok)` forward, `back: f (n + 1) = f n`) is accepted by both and
doesn't loop. I'd accept the refusal: the old acceptance came with a warning to remove the rule.
It is the orchestrator's or Matt's call, hence the line at the top.

### 2. A failing chain of `rewrite … then rewrite …` over nested `if`s takes about 2.4 times longer per level (c)

Each level whose rule took an `if` to its branch, and whose rest fails, restores, tries the rule
again (finds nothing), and elaborates the rest a second time; the rest does the same.
`SW-7925-probe-c6.sw.txt`: n nested `if`s on n different tests, each using its proof, and
`rewrite o0 then rewrite o1 then … rewrite o(n-1)` on a false statement. User CPU seconds
(a check of an empty file is about 1.3):

| n | before | now |
|---|---|---|
| 3 | 1.58 | 1.72 |
| 6 | 1.64 | 3.43 |
| 9 | 1.75 | 26.72 |

The same inside `cases m then (…)` (`probe-e6`): 1.72 before, 4.27 now at n = 6. Only proofs that
fail pay, and I found no accepted program that slows down (`cases then t` closing a goal by
itself didn't run the chain long enough to show: 1.6 s both, n = 8). But a failing proof is what
an editor checks on every keystroke, and callers that try a proof and go on pay too. Three or four
levels cost a tenth of a second. Smallest fix: when the second application of the rule finds
nothing, return the first try's error instead of running the rest again (keep the first error and
its state, or look for a remaining `if` on the test before restoring).

The error reported is the first try's in every probe (compared by diff with the baseline; the
only differences are the intended ones in 3 below). Eight repeats is linear: nine `if`s on one
test check with one `rewrite ok` (the whole probe file, four theorems, 1.50 s against 1.36); ten fail showing the one left, and
`rewrite ok, ok` proves it (`probe-h1`). That message doesn't say a limit was reached; ten such
`if`s is no real program.

### 3. The "nothing left" message names `True` after a `match` (messages)

```
theorem afterMatch ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = None :=
  match e: low ≤ high with
  | True => rewrite ok
```

Now: ``[E-REWRITE-MOTIVE] Error: `rewrite` has no `True` left to replace in the goal``, label
``the `if` on `True` is already at its branch``, note ``an earlier step replaced `True` and took
the `if` on it to its branch …``, ``drop this rule``. "Replaced `True`" is wrong and no "earlier
step" of a `rewrite` did it: the `match` did, and `ok` is by then `True = True`. Before, it was
the general motive message (`expected `True = x'`, but this has type `x'``), which was worse.
"Drop this rule" is right. Follow-up: where the left side is a constructor, say the test is
already decided by the `match` or `cases` above.

The ordinary case (`rewrite ok, ok` on one `if`) reads well: short, true, and says what to do.
Elsewhere the messages got better: the goal after rewriting is `Some { low = low, high = high,
ok = … } = None` in place of the written-out decision record, and the notes sending the reader to
`rewrite o5 then …` for tests already rewritten are gone (six such notes in `probe-c6` before).

### 4. `rewrite … at h` doesn't take the nested `if` (c), and docs/syntax.md doesn't say so

`rewrite ok at none then ?` with `none: nest low high = None` leaves
`none: (if again: low ≤ high then Some { … ok = again } else None) = None`; the goal form goes all
the way. `rewrite ok at none then cases` still closes, as before. The syntax.md sentence ("A
branch that holds an `if` on the same test is taken to its branch too") reads as covering both.
Either add the same fallback to `rewrite at` or say "in the goal".

### 5. "Never one a program writes" isn't so (a), harmless

```
theorem shown2 ∀ (n: Nat) (p: n = n → Nat) (e: (True: Bool) = True):
    p (({ holds = True, sound = e => byComputing, complete = h => byComputing }: Decidable (n = n)).sound e) = 0 := ?
```

Before: goal `p ({ holds = True, sound = …, complete = … }.sound e) = 0`. Now the same line, then
a new one: `computes to p … = 0`. So a proof the program wrote is shown as `…` (in the computed
form only), and a "computes to" line appears that differs only by that. It is a proof, so nothing
that matters is hidden, and `p`'s type says what it proves. Fix the doc comment on
`made_decision_proof`; perhaps don't print a "computes to" line that differs only in `…`.

## What I tried that held

- **Wrong branch or false display.** `rewrite over` with `(low <= high) = False` shows `None`;
  both arms of `match e: low ≤ high` show their own branch. A test the user wrote as `True`
  (`if h: True then n else 7`) is shown unchanged by both compilers (`if True = True then n else
  7`): its decision isn't a written-out record, so the new display doesn't fire. A decision behind
  a name (`(dec n).sound e`) is shown as written.
- **Open goals.** `rewrite ok then ?` on the nested `if` shows the inner `if` still there (the
  hole doesn't fail, so no fallback), once, with no duplicate goal.
- **Failure leaves no trace.** With a body that fails for its own reason (a wrong annotation, a
  hypothesis of another type) there is one error, about the goal past the `if`s; no doubled
  warnings or goals. `(rewrite ok, byComputing)` (a goal with an unknown) gives the same error
  in both.
- **`calc`.** A step `_ = Some { low, high, ok } := rewrite ok` over the nested `if` was refused
  and is accepted.
- **Goal index.** The snapshot gives "no lemma" for the three goals holding `…`: they can't be
  written as a lemma. The old text (the decision record with `transported along …`) couldn't be
  pasted either, so nothing is lost.
- `examples/accept/rewrite-if-nested.sw` draws a lint hint (`L-IF-NAME-UNUSED` on `ok`), since the
  outer name isn't used; cosmetic.

## Not done

No tests or suites run (the brief); proof terms of accepted programs not compared by hash (the
fallback runs only after a failure, by reading the code); hover not driven through the server,
only the committed goal-index snapshot read; `rewrite repeatedly` with rule sets not probed.
The review of SW-7887 wasn't in `docs/reviews/` of the worktree or of main, so it wasn't read.
