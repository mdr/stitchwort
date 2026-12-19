# Review of SW-6802 (conversion's alike walk costs a budget step per layer), commit b73db74d3b

Fable review of a kernel conversion change, 19 Dec 2026. Read, probed and
ran named tests; no code changed. Line numbers are the branch's files at
b73db74d3b. Follows
[SW-6794-kernel-alike-neutrals.md](SW-6794-kernel-alike-neutrals.md) (F1).

## Verdict: merge

No answer can change except to a new `E-RESOURCE`, and on 22 probes
(about 6,000 distinct declarations) no verdict or output changed and the
steps rose by 0.3% to 0.5% in total, 7% at most for one declaration. No
fix is needed before merging. Three notes (N1 to N3) are wording or
follow-up; the lane's finding about the unifier is confirmed (section 5)
and worth a ticket.

## 1. Can an answer change?

No, other than a comparison that now runs out of budget.

**The walk is the same walk.** Before, `alike` was
`memo.nested.is_multiple_of(ALIKE_EVERY) && same_value(a, b)`, and
`same_value` is `!shortcuts_disabled() && identical(Same::Values(a, b))`
(`value.rs:9409`), where `identical` is `identical_within(first, None,
None).unwrap_or(false)` (`9457`). Now it is the same stride test, the same
`!shortcuts_disabled()`, and `identical_charged(g, Same::Values(a, b))?`,
which is `identical_within(first, None, Some(g))` (`9465`). The two calls
differ only in `identical_within`'s third argument, `charge`, which is
used in one place: `charge.machine.budget.step()?` at the top of the loop
(`9489`). The second argument, which makes a solved unknown alike to its
solution (`same_when_solved`), is `None` in both, so that path is not
taken in either. So for every value form the answer is the one
`same_layer` gives (`9704`), whatever the form: glued calls (the same
unfolding cell, or one definition and alike spines), neutrals of every
head (stuck, folded, sealed, partial; heads, marks, spine by spine with a
cast's ends), `Data` (arguments by address first, `a1.ptr_eq(a2)`, then
one by one), closures and terms. Nothing in the walk reads a glued call's
unfolding or forces anything, charged or not.

**Errors are passed on at both call sites.** `recurse` returns
`Result<Resume>`; the glued arm is `alike(g, memo, a, b)? ||
same_spines(..)?` (`7408`) and the neutral arm is the guard `_ if alike(g,
memo, a, b)? =>` (`7417`). Both use `?` on the `Result<bool>`; neither
has an `unwrap_or`, `ok()` or `matches!` that would read an error as
"not alike". On an error nothing is recorded in `CallMemo` (the record at
`7409` and `7412` comes after the `?`), as before for an error from
`same_spines`. The uncharged `identical` could not fail, so its
`unwrap_or(false)` hid nothing; the charged one has no such fallback.

**Callers that swallow an error from `conv`** already existed and are not
made unsound: the elaborator's `conv(..).unwrap_or(false)` at
`rewrite.rs:4216` is inside a `limited` attempt, which sees the exhausted
budget and reports the attempt as over its limit. The kernel's own checks
pass `E-RESOURCE` on.

**One new way to fail that isn't the step count (N1, below):**
`Budget::step` also tests the stack floor (`budget.rs:1350`).

## 2. Determinism, the reference mode, the check cache

**Shortcuts off.** Confirmed: `alike` tests `!shortcuts_disabled()` before
`identical_charged`, so with the shortcuts off there is no walk and no
charge. For glued calls `conv_step` doesn't even hand the pair to
`recurse` (`7048`: `&& !shortcuts_disabled()`). The reference evaluator
(`reference.rs`) has its own comparison and is untouched.
`conv_shortcut::every_rejected_example_gets_the_same_verdict_without_the_shortcut`
passes on the branch (131 s).

**What the charge depends on.** `nested` (the depth of the comparison's
own recursion), the two values' structure, and which of their parts are
shared in memory (the address tests in `same_layer`, and the walk's
record of pairs past the first 64, which is only inserted into and
tested, never iterated, so the hash order doesn't matter). It doesn't
depend on `CallMemo`'s or the tree memo's contents: the walk is asked
before the tree memo for neutrals, and for glued calls only when
`CallMemo` has nothing for the pair, as before.

**Is that a new kind of dependence?** No. Step counts already depend on
sharing in exactly this way: the same-closure shortcut (`same_closure`,
SW-2730) and the memos' lookups (`value.rs:8906`, `9014`) charge through
the same `identical_within`. A declaration whose values share less in one
context than another (terms replayed from the check cache against terms
just elaborated, say) could already take different steps there. The
change adds charged work of the same kind, not a new source of variation.

**The check cache.** An entry is filed under the build's fingerprint, over
the driver's whole crate graph (`docs/proposals/check-cache-across-updates.md`,
"Today's key folds both questions into one fingerprint"), so a verdict from a build that charged differently is not
read by this one. `--carry-over` takes entries only from a build with the
same kernel side (`crates/core`), which then charges the same. I did not
trace whether an `E-RESOURCE` is ever cached; a declaration that fails is
elaborated again as far as I know, and nothing here changes that.

## 3. Budget risk

**Where a tight limit meets the kernel's `conv`.** The per-declaration
limit is 10 billion steps (`budget.rs:434`). The tight ones are
`Budget::limited` attempts in the elaborator (19 call sites):

| Limit | Steps | Runs the kernel's `conv`? |
|---|---|---|
| `cases` search (`cases.rs:213`, `659`) | 20,000,000 | yes, 20 call sites in `cases.rs` |
| `rewrite`/`match` search (`rewrite.rs:81`, `search_budget`) | 1,000,000 | a few: `rewrite.rs:1881`, `3939` (carried decisions only), `4216`; `rewrite/as_written.rs:934`; `matching/as_written.rs:570` |
| unconfirmed rewrite, motive check (`rewrite.rs:88`; `matching.rs:3533`) | 100,000 | through the same paths |
| one bounded comparison (`rewrite.rs:1931`) | 10,000 | no: `cx.unify` |
| read-back and `unify_within_read_steps` (`messages.rs:1274`, `compare.rs:1266`) | 2,000,000 | no: `cx.unify`, printing |
| mixed normal forms, forcing (`matching.rs:1704`, `untouched.rs:48`) | 50,000, 20,000 | no: `eval`, read-back |

Most tight attempts go through the unifier, whose own walk is still
uncharged (section 5), and it calls the kernel's `conv` at one place
(`unify/rules.rs:530`). So the change mostly lands on the kernel's check
of finished terms, under the 10 billion limit, and on `cases`, whose
largest measured search was 5.6 million of its 20 million.

**How much is added.** A walk that fails stops at the first difference;
one that succeeds replaces `same_spines`, which would have cost at least
a step a layer. Parts at one address are skipped by both. In a chain `d`
deep that differs at the bottom the walks add about `d² / 64` steps (the
doc comment's bound), 1.6 million at `d` = 10,000, small against 10
billion.

**Measured.** Main's release binary (547d84acf7's tree; it has SW-7129's
`check.rs` change the branch doesn't, which showed no effect: no
declaration's steps went down) against the branch's, `check --no-cache
--timings=all`, steps per declaration compared:

| Probe | Verdicts | Output | Steps, main | Steps, branch | Change |
|---|---|---|---|---|---|
| 10 examples (`omega-certificates`, `quot-protomap`, `case-tree-chains`, `nested-data-induction`, `proof-irrelevance`, `walk`, `function-equations`, `integers`, `indexed-families`, `decreasing-match-fact`), 4,872 distinct declarations with the library's | all accepted, both | identical | 94,918,686 | 95,353,886 | +0.46% |
| 11 more (`pattern-guard-equations`, `mutual-data`, `reify-fail`, `function-induct`, `walk-two-run`, `cases-recursive-once`, `match-induct`, `map-set`, `parse-lex-then-parse`, `rat-literals`, `method-cost`), 5,977 distinct | all accepted, both | identical | 167,677,516 | 168,503,774 | +0.49% |
| `Aoc.Year2024.Day22` (the 2,000-deep chain of SW-6787), 4,336 declarations, its own 67 | accepted, both | identical | 84,441,958 (own: 29,460,303) | 84,726,353 (own: 29,468,043) | +0.34% (own: +0.03%) |

No declaration's count went down; about two thirds went up. The largest
relative rises (declarations over 1,000 steps): `Std.Fail.toAbort` and
`Std.Abort.orFail` +7.1% (8,694 to 9,309), `Std.Fail.testOutcome` +6.0%,
`Std.Terminal.toIO` +4.8%, the rest under 6%. The largest absolute:
`Std.Parse.runFromOptionalLabelWholeNone` +76,944 on 6.7 million (+1.15%).
Nothing is near a limit: a declaration would have to sit within a few
percent of 10 billion, or a `cases` search within a few percent of 20
million, to flip.

**Tests run on the branch** (all pass):

- `stitchwort-driver` `proofs`, `/conv_shortcut|nat_add_rule|eta_fields|proof_equivalence/`: 41 of 41, 131 s (the step-measuring ones the lane skipped).
- `stitchwort-driver` `proofs`, `/rewrite::.*budget/`: 4 of 4 (the search budget's own tests).
- `stitchwort-driver` `resources`, `/running_out_at_any_point|conv|compar|budget|steps/`: 6 of 6, including `running_out_at_any_point_only_ever_means_no_answer` (34 s).
- `stitchwort-core` `it` `kernel::a_neutral_pair_that_is_not_alike_is_walked_at_a_step_a_layer`: passes. I did not rerun it without the fix; its assertion (at least 600,000 steps where the lane measured 12,520) can't hold uncharged.

**Residual risk.** A program whose `cases` or rewrite search sat within a
few percent of its cap now gets the "search ran out" outcome instead. I
found none; Overmind's rolling check covers the corpora. That is the
accepted kind of slip (fix or revert).

## 4. `docs/core.md`

Correct. The new sentences in rule C say what the code does: a step per
pair of layers whether alike or not, "as the memos' lookups do" (true:
`value.rs:8906`, `9014`), `E-RESOURCE` and never a changed answer, and no
walk or charge with the shortcuts off. One imprecision is N2.

## 5. The unifier's walks are uncharged: confirmed

`alike_calls` (`unify/calls.rs:637`) is `alike_depth(g).is_multiple_of(32)
&& stitchwort_core::value::same_value(a, b)`, uncharged, and
`alike_stuck` (`653`) calls it. Five asking points: `calls.rs:530` (two
glued calls), and `structure.rs:517` (sealed), `542` (blocked or stuck on
a pending unknown), `565` (opens by tree) and `602`.

Size: the same shape as F1. A pair that is alike but built apart is
answered "equal" for no steps at all, whatever its size; a pair that is
not alike is walked up to its first difference (last argument first) at
every meeting at a stride depth, then compared as before, and where the
unifier's record of pairs found different answers later meetings in a few
steps, `k` meetings cost `k` times the pair's size in time and nothing in
steps. Each walk is bounded by the pair's size in memory (pairs past the
first 64 are walked once), so this is uncounted time, not a hang. It
matters more than the kernel's did in one respect: the unifier is what
runs under the tight limits of section 3 (10,000, 100,000, 1,000,000
steps), which exist to bound time, and this work escapes them.

Worth a ticket: a charged `same_value` exported from core
(`identical_charged` is private) and used by `alike_calls`. Unlike this
change, that one lands on the tight attempts, so its lane should compare
verdicts and steps across the corpora, not a sample: a 5% rise inside a
10,000-step comparison can flip "an occurrence" to "not one". Other
uncharged `same_value` calls in the elaborator (`structure.rs:1183`,
`check/checking.rs:341`, `348`, `2550`) are one walk each, not at a
stride, and smaller.

## Notes (none blocking)

**N1. Trivial. A charged walk can also fail on the stack floor.**
`Budget::step` fails when the stack is below the operation's floor, and
the walk's first step is taken three small frames below `conv_step`'s own
(`recurse`, `alike`, `identical_within`). A comparison that reached
`recurse` within those few hundred bytes of the floor, on a pair that is
alike, was answered "equal" before and is `E-RESOURCE` now; a pair not
alike went on to `same_spines` and failed either way. The memos' lookups
have the same window. `alike`'s doc ("it can't make a comparison run out
of stack space") is true of the stack the walk uses, not of this.

**N2. Trivial, doc. "Nothing remembers a walk" is true of neutral pairs,
not quite of glued calls.** For two glued calls `CallMemo` records the
pair by its two unfolding cells (`Equal` or `ArgumentsDiffer`,
`value.rs:7409`, `7412`), and `conv_step` asks it first (`7050`), so the
same two cells are not walked twice in one comparison. What is walked
again is a pair alike or not at other cells (built apart), as the doc's
examples say.

**N3. Follow-up. The unifier's walk** (section 5).

## Not checked

- The whole examples suite, std, AoC and the formatter's proofs under the
  branch: the verifier's and Overmind's.
- Steps against a binary built from the branch's own base; main's binary
  differs by SW-7129's `check.rs` change.
- Whether `E-RESOURCE` verdicts are cached.
- The test without the fix (the lane's "12,520 steps" figure).

## Working friction

- The brief said to compare step counts with `--timings`; the default
  table lists only the 20 slowest declarations, and it took a few minutes
  to find that `--timings=all` gives a `steps` column per declaration on
  stderr. A line in `docs/testing.md` ("steps per declaration:
  `check --timings=all`, the `steps` column") would have saved them.
- `--no-cache` on one example re-checks the library too, so each probe's
  numbers are mostly the library's (useful here, but the example's own
  share needs filtering by `Main.`).
- The `resources` tests are `crates/driver/tests/resources.rs`; the brief
  didn't say which package, one `find` (under a minute).
- Otherwise none.
