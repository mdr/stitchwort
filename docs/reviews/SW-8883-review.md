# Review of SW-8883: a `match` on the wrong query refused in one pass

Reviewed: d473806bc4 on acd9c3c843, by reading and with programs checked by the compiler
before it (batch 94, 62fcccc9ff) and a release build of d473806bc4. 28 December 2026.

**Verdict: merge after two mends** (1 and 2 below). Nothing I ran is refused that was
accepted before. Two faults were found by reading; neither was reproduced with a program.
The examples suite was not run here.

## Faults

### 1. An arm answered from memory doesn't give back its late results (by reading, not run)

`known_arms::known` repeats `arm.kept` with `unfold_path::note_kept()`, but nothing repeats
`arm.kept_late`. An arm around it that fails in that way is then kept with `kept_late = 0`,
and `FailedArm::same_searches` takes it as known with the late search off. That is wrong
if the inner arm failed on what the late search found:

- way A, late search on: inner arm `I` (goal `g`) keeps a late result and fails; it is kept
  with `kept_late = 1`.
- way B, late search on, the outer `match` with another goal (the module's own usual case:
  "the other ways usually change the goal of the outermost `match` and leave those of the
  arms further in alone"): `I` is answered from memory, `KEPT_LATE` doesn't move, the arm
  `E` around it fails and is kept with `(true, true)` and `kept_late = 0`.
- way C, late search off (`late_retried`'s second run, inside something that undoes a
  failure): `E` is asked, `alike(true, false, 0)` holds, and it is "known to fail". `I`
  itself would have been checked again (its `kept_late` is 1) and may pass without the
  late search, which is what `late_retried` is for.

Before the change `E` was checked again in way C, as its searches differed. The first
component has half of the same gap: it adds `kept + kept_late`, and only `kept` is
repeated. `LeftForRetries::put_back` also puts back `KEPT` and not `KEPT_LATE`, which
only errs to the safe side.

Mend: in `known`, count the arm's `kept_late` again (the counter only; `note_late` also
tightens the budget and sets `Late::Used`, which is a separate question that was there
before), and put `KEPT_LATE` back in `LeftForRetries`. I had no program for it: it needs a
goal large enough for the late search, two ways of an outer `match`, and a last way that
fails.

### 2. The six large goals don't bound the memory (by reading, not run)

`drop_old_goals` counts different *goal pointers* among arms with more than 200,000 nodes
in all. `Question::nodes` counts the goal and every variable's type and value, and only the
goal is shared. Arms with one goal (shared, so one pointer) and large hypotheses, such as
an equation of a named `match` on the program, are all counted as one goal, and each keeps
up to 1,000,000 nodes of its own: up to `MOST_KEPT` (256) of them, some 12 GB at the 50 MB
a goal that the comment gives, for each worker on such a declaration. The handler proofs
this was written for have such hypotheses (`done: (recount …).apply house = Ok after`).

Mend: bound what is really held, for example the sum over large arms of the nodes not
shared, or apply the larger limit to the goal alone and keep 200,000 for the rest.

### 3. Small things

- `enter_branch` takes `proposition_differs` out (`replace(false)`) and only
  `Restating::note` puts it back. An error between the two (`eval(…field_ty)?` running out
  of a tried part's steps) leaves it `false` and loses what was noted before the branch.
  A guard, or the `replace` after the last `?`, closes it. Very unlikely to matter.
- `known` reads the goal up to the size of the largest arm kept at that place, for every
  check of an arm there, whatever that check costs; and `Question::same` then compares the
  whole goal with each candidate, with no shortcut for one pointer. Outside the step count
  (`aside`), so it refuses nothing, but it is time: section 25 already puts half of the 136 s
  on comparing.
- The doc of section 25 says the second attempt is left out where "what failed can't
  differ"; `restating_differs` and `matching::proves` run at every branch of a named
  `match` in every first attempt, passing bodies included, not only where a failure
  follows. Measured below: no cost that shows.

## What I tried to break and couldn't

**The body's second attempt (rule 3 of section 25).**

- *What differs in a second attempt.* `settle_propositions` is read in four places:
  `before_proposition` (the snapshot), `restate`, and the two new ones. `settle_own` does
  nothing unless a check queued since, or an obligation of its own, waits, which is what
  `own_left` asks, at `settle_proposition` and now at `settled_let`. `restate` changes a
  type only where `conv` holds, and the prediction says "the same" only if `conv` fails or
  the two are `alike_values` (alike but for names and places); then the second attempt
  only drops two caches (`reach`, the context's identity). Running out, or an error, in
  the prediction counts as "differs". So by reading the flag is set wherever the second
  attempt would do something else at that place.
- *Steps.* The skip takes fewer real steps and `count_again` adds the first attempt's to
  `known_arms::steps`, so limits set by "the steps something took" are as before. It can't
  make something run out that didn't.
- *What the first attempt leaves.* `left_for_attempts` has three things. I did not go
  through every field of `Decl` (see below), but ran bodies with a named condition whose
  first check fails and that something outside the second attempt then rescues:
  - `docs/reviews/SW-8883-review-probe.sw.txt`: `arithmetic` on `Date`s under
    `match g: n ≤ 5` and `match g: (3: Nat) ≤ 5`, rescued by tactics trying further. In
    `before` the old compiler runs the second attempt (it fails) and the new one skips it;
    both accept all five theorems. `beforeBoth` needs the restated `g` in the second of
    the two checks: both accept.
  - `byFacts` under `if g: k ≤ 5` and under a literal `match` (from
    `facts-negated-test.sw`), a local helper with `auto` under a named condition (from
    `catch-all-facts-local-helper.sw`), `settle-from-expected-by-unfolding.sw`'s `usePh`
    under both: the same retries fire and rescue in both compilers.
  - `http-rule-run-by-hand.sw`'s `staysFine` with a named `match` in the `allowed`
    argument, and in a `let` before the rule (rescued by `rows_known`), and a handler of
    `row-order-two-abilities.sw` with one (rescued by `row_order`): accepted by both; the
    new compiler doesn't skip there.
  - `named-match-literals.sw` and `named-if-literals.sw` themselves: accepted by both.
- *A restated arm that passed (`passed`).* It needs a proof goal, nothing open before and
  after, and no helper drafted, so it leaves nothing that another part reads. A lambda put
  off inside it leaves something waiting, which makes it count. No break found.
- *The first arm to fail (`fails_in_both`).* Only for a named proposition's `match` with
  a proof goal, nothing open at the arm, not restated, nothing noted inside. What is
  dropped is what the sibling arms noted; what was noted before the `match`, and in the
  arms around it, stays (`before`, and the outer arm's own `restated && !passed`). A
  literal test's `False` arm is never restated and its `True` arm always is, so the pair
  that looks dangerous (a `False` arm failing first beside a `True` arm that needs `h`
  restated) is right: the `False` arm does fail in both. In the second of the two checks
  the rule is off, and what the first check dropped is noted again there. No break found.
- *An arm's failure being fatal to its `match`.* `branch_failed` and
  `report_failed_branches` fail the `match` for any failed arm, in both attempts. Whatever
  catches that failure (a `cases` try, tactics trying further) catches it in both, and what
  fails after it notes for itself.

**An arm that kept nothing of the partial unfold (rule 2).** Fault 1 apart, I looked at
every reader of `unfold_path::enabled` and `late_enabled`:

- `rewrite::as_written::on_path` and `too_large_on_path` keep a result and don't count
  it, on purpose. Without the search that `rewrite` runs out or finds nothing, so off
  fails where on did.
- `matching::as_written::unconfirmed` tries `OnPath` between `Folded` and `Computed`
  when the late search is on, and returns the first that finds. If `OnPath` finds a place
  that `bind_unconfirmed` then refuses, nothing is counted (`note_late` comes after the
  binding), and with the search off `Computed` might find one that binds. I could not
  tell by reading whether that can happen, and it is the same assumption that
  `late_retried` already makes for the `match` itself. Worth a look by whoever mends
  fault 1.
- `rewrite::as_written::first`'s `settled` is computed from one more attempt when the
  step is on, uncounted. I did not follow what `settled` decides.

A known arm only answers where its failure is undone (`Fate`), and the last way is checked
in full, so each of these needs a middle way that would pass and a last way that fails.

**The memory (rule 1).** `drop_old_goals`'s indexing is safe: it is called after a large
arm is pushed, and the loop goes on only with more than six goals. The pointers compared
are of live arms. The loop ends, each turn dropping one goal. `share_goal` compares terms,
not pointers. The bound itself is fault 2.

**State.** `proposition_differs` is outside `Snapshot`, as `proposition_waited` is, so an
undone try leaves it set: the safe side. `LeftForRetries` takes it back after a search
for a message. `propositions_retried` puts the outer value back on each of its four ways
out. The one gap is in "Small things".

**Cost on programs that pass.** A definition with 60 nested `if h: big xs (n + i) ≤ i`:
412,044 steps and 65 ms of elaboration with both compilers, and the same peak memory.
The steps of `restating_differs` and `proves` are left out of the count, as said.

## Not looked at

- Every field of `Decl` against `left_for_attempts` (docs/reviews/SW-8881-what-a-search-leaves.md
  lists them): I sampled by programs, above, and did not read them all.
- The known-arm rules on a program: nothing I wrote kept an arm with a large goal or used
  the late search, so rules 1 and 2 were only read. `failed_arm_cost/named.sw` and trial
  18's C1 were not run.
- `cases_failed.rs`'s own memory of failed tries with the new `Rc` goal, `cases` tries
  and alternatives as callers, beyond `Fate`.
- Messages: which error is given where the second attempt is skipped (the editor's goals
  are then the first attempt's). The examples suite will say.
- Several workers at once, and the memory in practice.
