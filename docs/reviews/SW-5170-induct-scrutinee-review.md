# SW-5170 review: `f.induct` hypotheses for scrutinee and condition calls

Reviewer: Opus, paper lane, 29 Nov 2026. Read only: nothing built or run.
Branch `lane/SW-5170` (590500b72, bc92d9c0c) against `main`, read with
`git diff main...lane/SW-5170`, plus the branch's
`crates/elab/src/equations/induct.rs`, `crates/core/src/value.rs`
(`same_term`), `aoc/src/Aoc/Year2021/Day16/Day16.sw` and the lane's
readPackets statement dumps.

## Verdict: merge

Nothing is blocking. The statements are the note's rule. The de-duplication
cannot merge two different statements, and no principle or hypothesis is
lost by this change. Before closing the ticket, the orchestrator should get
the note's §5 before-and-after principle count from Overmind (finding 6).

## 1. The pinned statements and readPackets against the rule

The rule (note §5 part 2): each case has one hypothesis for each distinct
recursive call made before reaching it, at that call's arguments, and no
other. Order (note §2.4): the premises' calls in split order, then the right
side's.

- **count** (function_induct.rs:597). `eq2None`: `x rest`, `count rest =
  None`, `motive rest (count rest)`. `eq2Some`: `x rest n`, `count rest =
  Some n`, `motive rest (count rest)`. This is exactly the note's §2.1
  text. The hypothesis comes after the `n` binder and still names `rest`,
  so the shift past `n` is right.
- **settle**. `eq2IfTrueNone` gains `ih`. `eq2IfTrueSome` (`head rest`,
  `shorter`, `value`, `settle rest = Some value`) has exactly one
  hypothesis, `motive rest (settle rest)`: the right side's call was
  dropped as a duplicate. `eq1` and `eq2IfFalse` have none. Matches §2.5
  and §5 part 1.
- **tally**. The catch-all `eq2Alt2` premise is `∀ n => tally rest ≠ Some
  n`. Its call is under `n` but doesn't depend on it, so it is lowered out
  and stated once. The right side's `tally rest` is the duplicate and is
  dropped. The case has exactly one hypothesis, as §5 asks. `eq2Some` has
  one.
- **flag**. Both `eq2IfTrue` and `eq2IfFalse` have `motive rest (flag
  rest)` after the condition. Correct.
- **weave**. `k` is a motive parameter, not a fixed prefix, as §5 expected
  (§2.3 item 3).
  - `eq1IfTrueNone` has `motive (k + 1) restB restA (weave (k + 1) restB
    restA)`.
  - `eq1IfTrueSome` has that first, then `motive k restA restB (weave k
    restA restB)`, after the binder `n` and the premise.
  - `eq1IfFalse` and `eq2` have none.

  The arguments are swapped where the source swaps them and unswapped where
  it doesn't, and `k + 1` is in the right hypothesis. No index slip.
- **readPackets** (rp-main/new-statement.txt, split per case, against
  Day16.sw's `readPackets`). Only cases 10-13 and 16-19 differ.
  - Cases 10-13 are the four cases below `match readPackets Filling
    (BitReader.of inside)`: `None`, `operatorOf … = None`, `shorterAfter`
    true and false. Each gains `motive Filling (BitReader.of inside)
    (readPackets Filling (BitReader.of inside))`.
  - Cases 16-19 are the four below `match readPackets (Packets count.value)
    after`. Each gains `motive (Packets count.value) after (readPackets
    (Packets count.value) after)`.
  - Cases 12 and 18 have the scrutinee's hypothesis, then `motive later
    following (readPackets later following)`. In 12, `following` is the
    `afterLength.read` result (the sub-call's reader is `snd`). In 18 it is
    the sub-call's result. Both are correct per the source.
  - Cases 14 and 20 (`¬shorter`, no call made) have none.

  This is exactly §2.5.

Index arithmetic, in induct.rs:1059-1084. For premise `j`, `calls` runs at
depth `j`, which is the premise type's context. The results are shifted up
by `depth - j` past the binders after it: the premise itself and the later
ones, all innermost. Cutoffs:

- each `under[i]` type is shifted with cutoff `i`;
- `args` and `proof` with cutoff `under.len()`.

This matches `Ih`'s contract (induct.rs:98-108: `args` at the case depth
plus `under.len()`) and `Term::shift(by, cutoff)` (core/src/term.rs:617).
After the shift, premise hypotheses are at the same depth as the right
side's, which `calls(…, &cur, (depth, 0), …)` produces. The printed
statements would show a slip as a wrong name, so the pins do catch one.

## 2. De-duplication (`distinct`, induct.rs:2871)

- It compares `under` (length, icity and type of each binder) and `args`
  (length, icity and term), and nothing else. A hypothesis's statement is
  built from exactly those (statement at induct.rs:1443-1473, proof at
  :1804-1834), so equal parts mean an equal statement.
- All the hypotheses it compares are at one depth (finding 1). Two `under`
  lists of equal length put each pair of compared terms at equal depth too.
  So no comparison crosses depths.
- `same_term` compares de Bruijn indices and `Def` ids exactly
  (value.rs:7971-7973), ignoring only binder names and locations. It is
  syntactic, which is stricter than the note's "convertible": it may keep
  two convertible copies (`f (n + 1)` and `f (Succ n)`), but it can never
  merge two different statements. Not blocking. Lean's `deduplicateIHs`
  also compares by type, and I haven't checked whether it compares up to
  defeq.
- **Decrease proof of the kept copy.** The first copy is kept, which for a
  scrutinee duplicate is the scrutinee's call. Its proof was made in the
  premise's context, a prefix of the case's, and is shifted into it, so it
  is valid wherever the later copy's would be. Keeping the earliest is the
  safe choice. The kernel checks it in any case.

## 3. Anything lost (D3688)

- **No principle refused.** A premise whose `calls` walk stops with
  `Stop::Skip` adds nothing and is skipped (`continue` at :1064). That
  covers a call under a dependent binder, `f` not fully applied, and a case
  tree. Before the change, premises weren't walked at all, so every
  principle made before is still attempted with at least the hypotheses it
  had.
  - The `all(ihs.is_empty())` refusal (:1143-1147) now fires for fewer
    definitions, never more.
  - Only a non-Skip error (budget) from a premise walk is new, at :1066.
- **No hypothesis dropped.** The right side is walked exactly as before
  (:1085). `distinct` removes only statement-equal copies.
- **Changes on purpose.** None of these is a narrowing or an added
  condition, and all are in the note and Matt's D3810. Existing proofs that
  apply a changed principle by position need a new binder or new names:
  - cases gain binders;
  - `f rest ++ f rest` now gives one `ih` where it gave `ih1 ih2`;
  - a scrutinee call that changes a leading parameter moves it from the
    fixed prefix into the motive (`fixed_at`, :1154, now sees premise
    hypotheses).

  The lane checked Day16, Day18 and the recursion audit, not std or all of
  `aoc/`. Overmind's rolling check will show any use that breaks.

## 4. The lambda case

Keeping today's behaviour is sound. A principle whose case lacks a
hypothesis asks the user for more, so it is weaker, never false, and the
kernel checks it anyway.

Could it mislead? The statement claims nothing about the omitted call, and
syntax.md's new bullet says it in so many words: "A condition or scrutinee
call under a binder its arguments depend on adds none". So a reader of the
docs isn't misled. What a reader of `stitchwort doc f` alone sees is a case
with fewer `ih`s than calls, and no note saying so.

This deviates from the approved note (§2.3 item 4 recommended refusing, and
D3810's cost line names that refusal). But the deviation keeps strictly
more principles, so it is a widening of what the approved design would
accept, not a narrowing. Recommended as the orchestrator's call: keep it. It
is also the end state G4 (hypotheses under binders) would build on. One
inconsistency remains: the same call in a right side refuses the whole
principle (induct.rs `calls`' `lower`), while in a premise it is silently
skipped. Worth a line in the note, finding 7.

## 5. Other findings

| # | Finding | Blocking |
|---|---|---|
| 5a | **Guards aren't scanned.** The premise loop starts at `tk` (:1059), so the row's own hypotheses (a guard's `Hyp::Guard`, a later row's `NotGuard`) aren't walked. If an arm's guard can call `f` recursively (`\| [x, ..rest] if f rest == None => …`), that call is "made on the way to the case" and gets no hypothesis. This is unchanged from before, so not a regression, but it is a gap against the stated rule. I don't know whether such a guard passes elaboration and gets equations: not run. Suggest a probe ticket. | no |
| 5b | **History in comments.** The comments at induct.rs:91 and :1056 say "as before SW-5170". Under CLAUDE.md's comment rule they should state the behaviour and its reason ("so that no principle is refused for a call it can't state"), not the history. | no |
| 5c | **Shadowed `k`.** The inner `let k = ih.under.len()` (:1071) shadows the row index `k`, which is used later in `Case { row: k, … }`. It's correct, because the inner `k` is block-scoped, but it is easy to misread. Rename it `under`/`nu`. | no |
| 5d | **Weaker `bits` assertion.** The test's `bits` check is now `why.contains("several")`, which would also pass on an unrelated message containing the word. A longer phrase would be firmer. | no |

## 6. What the lane couldn't measure

The note's §5 measurement is the count of principles made before and after,
from the ignored `the_librarys_inducts` and `a_projects_inducts` tests in
function_induct.rs. It is a whole-project run, for Overmind. Expected: more
principles, none lost.

One route to a loss exists that reading can't rule out. A new hypothesis's
recursive call (structural) or carried decrease proof (`decreasing`) could
make the kernel refuse a generated proof that used to pass. The principle
would then be skipped with "the kernel refused the generated proof". I see
no reason it would: the call is the definition's own, already accepted at
those arguments. The count is still what confirms "none lost", so ask
Overmind for it at or after merge.

## 7. Docs

syntax.md, guide ch. 10, function-equations.md and functional-induction.md
are updated and read correctly. Not blocking: function-induct-scrutinee.md
§2.3 item 4 still says the lambda case "is refused". Add an as-built line
saying it is kept and why, so that the note doesn't contradict the code.
