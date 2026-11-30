# D3819: may a failed `rewrite` settle earlier waiting checks and try once more?

Fable paper lane, 30 Nov 2026. Read only. Probes ran with main's binary
(`r5238/main-sw`) and the lane's (`d3819/lane2-sw`, a copy of the worktree's release binary built
12:48, with the review fixes; the review's `r5238/lane-sw` predates them). Probe files:
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/d3819/`
(`q1.sw` to `q8c.sw`, `lean/a.lean`, Lean 4.35.0 sources in `lean/`).

## Recommendation in short

**Recommendation: a different end state, with the lane merged as a labelled interim.** Do not
restate invariant 3 as "a failed `rewrite` may retry".

**The problem.** `let big := e => e.snd > 1` leaves `e.snd` waiting for `e`'s type. The docs promise
it "is then elaborated as it would have been with the type known at once" (docs/syntax.md). That
holds at the end of the declaration, but not for anything that reads the term earlier. Measured,
four readers see the unsettled term today, where the annotated `let` checks:

| Reader | Probe | Main | Lane |
|---|---|---|---|
| a `rewrite` rule | `r5238/p1.sw`, `q5.sw` | refused | checks (the retry) |
| a fact given to `arithmetic` | `r5238/p2.sw` | refused | refused (SW-5254) |
| a `calc` step | `q2.sw` `viaCalc` | refused: "the chain proves `… (e => (x => 1 < x) e.snd) …`" | refused (new) |
| a type written with the `let` (`let asProp: small x := less`) | `d3816/probe/c.sw` | refused | refused (SW-5240) |
| a rule's own number literal whose type the `let` would say | `q8b.sw` | refused, error at the `let` | refused, same (new) |

The lane fixes the first row by a mechanism that only a failing `rewrite` reaches.

**The change.** Restate invariant 3 by scope, not by failure: *a check left waiting in a `let`'s
value is also resumed at the end of an application that uses the `let`'s variable*, without
defaults, beside that application's own checks (W1). The `let` is transparent, so this is the
resume point the check would have had if the function were written at the use. No retry, no
tactic-specific code. I call this "use adoption" below.

**What it should do** (predicted, not built): all five rows check, because each reader's term
goes through an application that mentions the `let` (`big e`, `get x`, `small x`,
`List.lengthFilter xs big`). The user's rule stays the one sentence already in the docs. The
retry's flags, second run and `rule_depends_on_older` go away. It needs a pilot before anyone
relies on it (estimate: 1.5 to 2.5 hours on Opus, uncertain; stop rule and predictions at the end).

Until the pilot reports: merge SW-5238 (no invariant question), and merge SW-5239's retry as an
interim, its line in the note reworded from "Restated" to "interim exception, to be replaced
(D3819)". It is safe in the sense that matters (below), and D3816's option B needs it now.
If the pilot fails, the fallback is "accept with changes" (option R below).

## Why invariant 3 exists

`docs/proposals/postponement/review-1.md` §6 ("Keep it scoped. I would make this
non-negotiable") and its opening section: the kernel guarantees soundness but not *coherence*
(scheduling choosing between two well-typed elaborations) or *predictability*. The evidence was
`examples/reject/postponed-lambda-second-error.sw`: with W1 unscoped, `c.size` was resumed three
times inside attempts later undone, under three transient states, and the route that survived was
not the one an elaboration without postponement reaches (postponement.md §5.6, §6.2). So the rule
protects one thing: **a check must not run inside a speculative attempt that doesn't contain it,
and so fail or steer that attempt for a reason not written in it.** Determinism and defaulting
order are protected by other invariants (creation order; 5, restore; 7, defaults only at
declaration level or in a closed rule).

## Does the restated form keep the guarantees?

- **Determinism: yes.** Creation order, snapshots around both runs, both flags restored on every
  path (read in `queue.rs`, `rewrite.rs`; the review's F6 is fixed).
- **"Nothing that succeeds or waits today takes this path": true per tactic run after F1.** The
  retry now sits only in the branch where `search_pending_in` is `None` (`tactic_or_wait`,
  `WaitingTactic::resume`), that is, where main returns the error.
- **"Only turns rejections into acceptances": true per tactic, not per program.** `q4.sw`: a
  `rewrite` inside a record update `{ h | fact = rewrite … }`. Main tries the type-kept reading,
  the rewrite fails, and main goes on to the fresh-parameter reading (its error shows goal `_`,
  the second reading's). The lane keeps the first reading. Main rejects both readings here, so
  this is rejection to acceptance, and the reading kept is the one the annotated `let` gets
  (`q4a.sw` checks on both). I could not build a program main *accepts* by its second reading
  that the lane then reads differently: the second reading would have to run the same tactic to
  success with its rule still unsettled, and a rule whose searched side holds a waiting part
  never matches (`q1.sw`: "found no `(_xs.filter (e => _)).length`"). So the hazard is real in
  principle and I believe very narrow; not proven empty.
- **Isolation: bent more widely than the wording says.** On the retry every rule resumes *every*
  ready check from before it (F8, still so), including checks unrelated to the rule, inside
  whatever attempt encloses the tactic. `q5.sw` (an unrelated waiting `let` beside the rule)
  checks, so no harm seen, but when an unrelated check runs now depends on whether some rewrite
  failed first. That is the property the review asked to keep.
- **Defaulting order: a hole remains (new finding).** `q8b.sw`: `let get := e => e.snd`, then
  `rewrite wrap (get x + 1) then h` with `x: (Nat, Int)` and a generic lemma. `settle_rule`
  defaults the rule's own literal `1` to `Nat` before the `let`'s `.snd` (ready: `get x` fixed
  `e`) is resumed. The rewrite happens to succeed on its first run, so the lane doesn't retry;
  the declaration then fails at the end with "expected `Nat`, but this has type `Int`" *at the
  `let`*. The annotated `let` checks (`q8c.sw`). Same on main. This is also the standing
  counterexample to failure-gating: a tactic that succeeds with the unsettled term, and a
  program that still fails where the annotated one checks. (In a debug build
  `assert_rule_closed` should fire here: the literal waits on an unknown made outside the rule.
  Not tested.)

Summary: the lane's exception is safe enough to ship, but as an end state it is one reader, gated
on a failure the user can't see, with a second run of the tactic.

## Alternatives, by end state

| | User's rule | Covers | Invariant 3 | Cost |
|---|---|---|---|---|
| **Lane: retry on failure** | none visible; "rewrite works, `arithmetic [fact]`, `calc`, ascriptions don't" | rewrite rules that fail first | exception, gated on failure, resumes every older ready check | built; a patch per reader to extend (SW-5254 is the second) |
| **R: settle before reading** (accept with changes) | "a tactic reads its rule or fact settled" | rule, fact, `calc` step, `cases`: each a call to one shared function | exception at named reading sites, always, limited to what the term depends on | small: delete the gate and second run; move the resume before the rule's own defaults (fixes `q8b`); call it from `settled_fact`, calc |
| **Use adoption** (recommended) | the sentence already in the docs: settled at the use, as if written there | everything that goes through an application: all five rows | restated by scope; no exception | new: ownership of a `let` value's checks, a note of which `let`s an application mentioned; unproven |
| **Make the rewrite wait** | "rewrite waits for the let" | only where an earlier use fixed the type (`countsAfterUse`) | kept as is | small, but `countsByRule` deadlocks: waiting undoes the rule, which is what fixes `e` |
| **Settle at the `let`** | n/a | nothing: the type is by definition not known at the `let`; needs body-first `let` (rejected, D2011) or generalisation over record fields | | |
| **Lean's order: tactics last** | "proofs run after the terms are settled" | earlier-use cases; not rule-fixes-type | kept | not viable: Stitchwort's tactics run in place and their results feed later terms |
| **D from D3816: retry the declaration with the `let` annotated** | "an untyped `let` function takes its first use's whole type" | every reader, since it is the annotated program; not `q1`-style rules with `_` | kept as is | 1.5 to 2 h (D3816's estimate); each such declaration checked twice; a third retry mechanism; needs the use's type closed at the `let` |

Why use adoption over R: R is correct but is a list of sites, and this area's history is
"patched these one at a time and didn't converge" (postponement.md, stage 4). Three unpatched
readers turned up in an hour. Use adoption puts the resume where the information arrives (the
application that fixes `e`'s type), so readers need no knowledge of it.

Why it respects what invariant 3 protects: an adopted check runs only inside attempts that
contain a use of its `let`, which is where an inline lambda's checks run today. A failure there is
a failure written in that attempt (through the transparent `let`). The Counts example is
unaffected (no `let`), and its `let` form would behave as its inline form does.

Not covered by any option except the hand annotation: a rule that leaves the type to the match,
`rewrite List.lengthFilter _ big` (`q1.sw` refused on both; annotated `q3.sw` checks).

## What Lean 4 does (sources at tag v4.35.0, and run on 4.35.0)

- A `by` block is a pending synthetic metavariable of kind `.tactic`. The loop in
  `synthesizeSyntheticMVars` (`src/Lean/Elab/SyntheticMVars.lean:611-645`) resumes postponed
  terms, then applies default instances, then resumes with errors forced, and only then runs
  tactics (`runTactics := true`, line 640), going round again if a tactic made progress. So
  tactics see postponed terms settled, defaults included.
- Inside a tactic, the pending list is emptied and restored (`Tactic.run`,
  `src/Lean/Elab/Tactic/Basic.lean:95-113`), and a term elaborated by a tactic settles only what
  it created (`runTermElab`, `Tactic/ElabTerm.lean:31-41`; `rw` uses
  `elabTerm stx none true`, `Tactic/Rewrite.lean:28`). That is invariant 3, kept strictly.
- Run (`lean/a.lean`): with `let big := fun e => decide (e.2 > 1)`, a term use before the `by`
  (`let kept := xs.filter big`) makes `rw [lenFilter xs big]` work; with only the rule to say
  `e`'s type, Lean reports "Invalid projection: Type of `e` is not known" at the `let` and the
  `rw` fails. So Lean accepts less than the lane does here, by ordering, not by retry.
- Lean's own note on the gap (`SyntheticMVars.lean:490-502`, on issue #1380): "The ideal
  solution is to make sure a tactic 'resolves' all pending metavariables nested in their local
  context and target type before starting tactic execution." That is dependency-directed
  settling before the reader runs (R or use adoption), not a retry after failure.

## The strongest case against this recommendation

Use adoption is unbuilt, and it widens where declaration-level checks run inside attempts on
*every* application that mentions such a `let`, not only on a failure path. That is closer to the
unscoped W1 the review rejected than the lane's narrow, measured, reviewed exception is. It will
move hashes and may change which reading a try-and-undo site takes in accepted programs, where
the lane changes none per tactic. Sketched savings in this code base have come in under
prediction before. Someone who weighs "reviewed and working today" over "one rule" should accept
the restated invariant with R's two changes (resume before the rule's own defaults; share with
facts and `calc`) and stop there. My reply: migration doesn't count, the lane's form already
needs a second and third patch, and the pilot is cheap enough to find out.

## Pilot (if Matt agrees)

Opus, 1.5 to 2.5 h, stop at 3 h and report. Predictions to compare with the outcome: `p1.sw`
`plain`, `p2.sw` `viaFact`, `q2.sw` `viaCalc`, `d3816/probe/c.sw`, `q8b.sw`, the lane's two accept
examples all check with the retry removed; `let-lambda-waiting-rewrite-still-fails.sw` and
`postponed-lambda-second-error.sw` keep their errors; `q1.sw` still refused. Then hash_stability
over prelude, examples and projects by the verifier, with the moved terms read.

## Findings worth tickets

1. `q8b.sw`: a rule's own literal is defaulted before a ready older check that would say its
   type; error at the `let`. Main and lane. (Debug builds: check `assert_rule_closed`.)
2. `q2.sw` `viaCalc`: a `calc` step through such a `let` is refused, the message showing the
   unsettled `(x => 1 < x) e.snd`. Main and lane. Same family as SW-5254.
3. `q4.sw` on main: the error shown for a `rewrite` in a record update is the second reading's
   (goal `_`), not the first's. Cosmetic.
