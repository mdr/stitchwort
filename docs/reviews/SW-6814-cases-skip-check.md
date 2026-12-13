# SW-6814 review: a `cases` arm skips `check`

Review of merge 52e6ad17d (SW-6823, paper lane, Opus, 13 Dec 2026). It is
a read of the code only: no builds or tests were run. Line numbers are
`52e6ad17d^1` (written "old") for the `check` path and `52e6ad17d` (written
"new") for the change.

**Verdict: keep as merged.** Fix forward with small follow-ups (findings 1
to 3). Nothing found changes what is accepted or refused, the terms, or
what the editor shows in a way a user would notice.

## 1. What the `check` path did for an inner arm, and what `split_arm` does

Old route for an arm whose right-hand side is the split's own `cases`:
`check_leaf_in` → `check` (check.rs:7645) → `check_inner` (8299) →
`check_special` (8343) → `check_value` (8624) → `tactic_against` (8943) →
`inside_proof` (lift.rs:468) → `check_cases` (cases.rs:362) → `cases_goal`
(383) → `node` (697), then `lift_proof` (lift.rs:407). New route:
`check_leaf_in` (lib.rs:7316-7320) → `split_arm` (cases.rs:437) → `node`.

| Effect on the old path | Where | New path |
|---|---|---|
| Stack/nesting guard, `budget.nesting(PASS)` | check.rs:7646 | Kept (cases.rs:439). It also adds one to `visits`; see finding 7. |
| Effects memo scope, `performs_memo::scope` | check.rs:7647 | Dropped. Not needed: the memo is a cache. Without the scope, a walk rooted at the inner `cases` isn't `live` (performs_memo.rs:158-163), so nothing is recorded for it, and nothing can outlive its expression. `may_perform_at` of `Expr::Cases` is `false` anyway (effects.rs:2829). |
| Probe goal on entry, `note_probe` | check.rs:7666 | Dropped. Not needed (see below). |
| Membership lint candidates | check.rs:7667 | Not needed: only for `App` and `=`. |
| Span stack and `cx.span`, `with_span` | check.rs:3100, 7651 | Kept (`arm_enter`/`arm_leave`, cases.rs:455-473). `rhs.span()` is `run.span` (ast.rs:788, and `split_alternative` checks they're equal). |
| `absurd_for_proposition`, `whole_test` | check.rs:7652, 13728 | Not needed: neither applies to `Expr::Cases`. |
| `check_special`: probe name, `walk`, interpolation, brace arguments, named constructors, `type_former`, `check_clause_result`, `name_unknown_type` | check.rs:8343-8400 | Not needed: each looks at `Var`, `App`, `Walk` or `Interpolated` only (data_auto.rs:198, matching.rs:632). |
| Forcing the goal | check.rs:8371 | Kept (cases.rs:417). A force error falls back to `check`, which reports the same error. |
| Divergence case body | check.rs:8381 | Falls back (cases.rs:414). |
| Computation goal, `comp_special` (`comp_parts`) | check.rs:8385, 8402 | Falls back (cases.rs:421); an `Err` from `comp_parts` falls back too. |
| `performing_special` | check.rs:8388, 8436 | Not needed: `may_perform_at` is `false` for `Cases`. |
| `type_names` when a `Sort` is expected | check.rs:8307 | Not needed: `type_names` marks nothing for `Cases` (check.rs:13621). |
| `comp_headed`, `check_comp_value` and its error frame | check.rs:8317 | Falls back (cases.rs:420). |
| `written_expected`, the goal as written for messages | check.rs:8630-8631, 8651 | Kept (`arm_enter`, same `Value::Call` test, on the unforced goal as `check_value`'s `named`). |
| Implicit `Π` goes to `check_value_against` | check.rs:8637-8643 | Falls back (cases.rs:419), on the forced goal, as old. |
| `inside_proof`: `proof_depth` + 1 | lift.rs:479-486 | Falls back when `may_lift` holds; otherwise it doesn't matter (question 2). |
| `lift_proof` | lift.rs:407-424 | Falls back when `may_lift` holds; otherwise old `lift_proof` returned the proof unchanged. |
| `check_cases` / `tactic_or_wait` | cases.rs:362-367 | Not needed: `cx.cases` is set, so old went to `cases_goal` and then `node` with the same run (cases.rs:387-393). `split_alternative` checks the same span. |
| Error notes, `explain_check_error` | check.rs:7658, 7681 | Dropped for the inner level. The outer `check` of the written `cases` still adds them, with the outer goal; see finding 4. |
| Hover/probe after the check, `note_expr` | check.rs:7674 | Dropped. Not needed (see below), apart from finding 6. |
| `note_value_subject` (metas at the goal's head) | check.rs:7675, 7690 | Dropped; see finding 4. |
| `Term::Loc(span, …)` | check.rs:7660 | Kept (cases.rs:444). |

**Notes at the `cases` span.** All levels share one span. On success the
outer `check`'s `note_after_check` runs after every inner level and
replaces what they wrote: a probe at the same span keeps the newest
(goals.rs:1876-1906), and `expr_types` is a map insert (nav.rs:975). On
failure, the `attempt` that failed restores its snapshot
(cases.rs:586-601), and the snapshot holds the probe's pending context
(undo.rs:69, 83, 121) and navigation. So both old and new end with the
outer `cases`'s own note. The lane's claim holds. `cases.rs` itself writes
no probe or step notes.

## 2. Is `lift::may_lift` exactly when `inside_proof`/`lift_proof` act?

No, but the difference is safe: `may_lift` is a superset. `may_lift` is
`proof_depth == 0 && lifts_proofs && mark == Proof` (lift.rs:558-562, new).
- `lift_proof` lifts only if those three hold *and* the proof isn't a bare
  variable or already-lifted meta *and* the span is elaborated again
  (lift.rs:417-424). So `!may_lift` means `lift_proof` leaves the proof as
  it is.
- `inside_proof` adds one to `proof_depth` when `lifts_proofs && mark ==
  Proof`, whatever the depth. When `may_lift` is false only because the
  depth is already above 0, old raised it from n to n+1 and new leaves it
  at n. `proof_depth` is only ever compared with 0 (lift.rs:421, 559;
  decl.rs:591), so nothing inside the case can tell.
- Both use the unforced goal for `mark_of_type`, as `tactic_against`
  passed `named`. An `Err` from `lifts_proofs` falls back (`unwrap_or(true)`)
  to `check`, which raises the same error.
- `lifts_proofs` depends on the owner stack and `body_erased`, which a
  split doesn't change.

So no proof inside nested `cases` lifts now that didn't before, or the
other way round. The outermost `cases` still goes through `check` (its
`cx.cases` is `None` or another run), so its own lifting is unchanged.

## 3. Does `generalised_split` keep the four frames' steps?

Yes. Compared with `generalised_named` → `generalised_scrut`
(matching.rs:954 old) → `generalised` (1373) → `generalised_now` (1827) →
`generalised_skipping` (1863), for `skip = Some(_)`, `absurd = &[]`,
`kind = Match`, `on_path = true`:
- `base` before `mark`, as before; `one_scrutinee`'s error is returned after
  `cx.reset(mark)`.
- `blocked` with `skip` set returns `Box::<Read>::default()` and never waits
  (old matching.rs:1406-1413). New makes the same default read.
- `generalised_read`'s `Unconfirmed` → `unconfirmed_now` with the same
  arguments; then `reset(mark)`.
- `generalised_bind(...)?`; then `in_arms` with `p.not_found` taken; then
  `after_generalised` (including `warn_if_solved(cx)?`); then `reset(mark)`.
  Each early return resets, as `generalised_scrut`'s unconditional reset
  did.

`in_arms`/`enter_arms`/`check_arms`/`leave_arms` keep their order too:
compile (the only `?`), scrutinees noted, statement replaced; the
alternatives (with `scrutinees.truncate(known)`); `drop(compiled)`,
statement put back, `forget_scrutinees`, then the old `leave_arms` body.
`missing::merge` and `warn_unreachable_unless` keep their meaning.

## 4. Accepted or refused differently?

I found no case either way. The fallbacks cover every place where
`check_special`/`check_inner`/`check_value` would take a `cases` elsewhere.
The rest of what `check` does there either doesn't apply to `Expr::Cases`
or is a note. Differences beyond the terms:
- Deeper nesting now fits the stack guard: more is accepted where the stack
  is small. That's the point of the change, not a narrowing (D3688 is about
  accepting less).
- Fewer `nesting` calls means a smaller `Budget::clock` (budget.rs:1031).
  `search_at` caps its work by the clock (search_at.rs:593, 1017), so a
  search at the cursor now has slightly more room inside a nested `cases`.
  That only accepts more, and stays the same from run to run.

Nothing here is a scope question for Matt.

## 5. Editor-visible changes

- Goals at the cursor: on the `cases` text itself, unchanged (section 1).
  Inside the `then` body or a hypothesis, the spans are smaller and are
  noted by their own `check`s, unchanged.
- Hover over a selection: unchanged, apart from finding 6.
- Error spans: `cx.span` and the budget span stack are set as before, so
  errors point at the same place. Notes may differ in edge cases (finding 4).
- Tests: none covers a probe or hover at a nested `cases`. `goal_at.rs`,
  `elaboration/at.rs` and `lsp/tests/it/features.rs` don't place a cursor
  on a `cases` (finding 3).

## Findings

1. **should-fix: no test reaches a fallback.** `split_alternative`'s four
   fallbacks (cases.rs:414, 419-422) are what keep the change sound, and
   none of them is reached by a test that would fail if one were dropped.
   `hash_stability` only covers shapes that std and the projects happen to
   have. Suggested tests (`elaboration/nesting.rs` or a cases test file):
   (a) a `cases` whose split leaves an arm goal under an implicit `Π`
   (`∀ {n}, P x n` split on `x`), checked and with the same term as
   `match` by hand; (b) the probe at a nested `cases` (finding 3's test)
   also pins the success path.

2. **nit: dead code after the refactor.** `generalised_named`'s `skip` is
   now always `None` (its only caller, walk/mod.rs:2345). So
   `generalised_skipping` (matching.rs:2010, new) is unreachable, and so is
   the `Some(_)` arm in `generalised_now` (matching.rs:2000). The doc of
   `generalised` still says "`cases`' split (`skip`) doesn't wait"
   (matching.rs:1517), but `cases` no longer goes through it. Fix: drop
   `skip` from `generalised_named` and `generalised_skipping`, keep `skip`
   only where `unconfirmed_now`/`generalised_read`/`generalised_bind` need
   it, and reword the doc. Two copies of the split logic would otherwise
   drift.

3. **nit: no test of what the editor shows at a nested `cases`.** Add a
   `goal_at` test with the cursor on the keyword of a two-level `cases`
   (one that succeeds and one whose inner case fails), and check that the
   goal shown is the outer `cases`'s. That pins the claim in section 1,
   which rests on the order of notes and on undo restoring the probe, and
   neither is obvious from `split_arm`.

4. **nit: the inner level's error notes and meta subjects are gone, and the
   doc says otherwise.** `explain_check_error` used to run with each inner
   arm's goal. Now it only runs at the outer `check`, with the outer goal.
   `numbers::explain_default` only fires when the goal is a bare meta
   (numbers.rs:1201), and `new_types::mismatch_note` reads
   `new_type_of(expected)`. So a new-type note could differ only if a case's
   goal has a different `new` type at its head from the outer goal. I don't
   know of a program where it does. `note_value_subject` for metas at the
   head of an inner goal is gone too (`E-INSTANCE-UNKNOWN-TYPE`
   suggestions). `split_alternative`'s doc (cases.rs:404-410) says "the
   explanations it adds to errors are added there too". That's true of the
   outer goal only. Fix: say so in the doc, or leave it as it is.

5. **nit: `may_lift`'s doc slightly overstates.** "unless this says no,
   `inside_proof` and `lift_proof` leave it as it is" (lift.rs:555-557,
   new). Actually `inside_proof` still adds to `proof_depth` when the depth
   is already above 0. It's harmless because `proof_depth` is only compared
   with 0. Fix: say that in the doc, so whoever later reads the depth as a
   count knows `split_arm` depends on it.

6. **nit, an improvement: hover over a selection no longer keeps a stale
   "unfolded" type.** `flush_navigation` inserts `expr_unfolded` only when
   there is one (nav.rs:977-979). Before, an inner arm's unfolded goal could
   stay at the `cases` span when the outer goal had none, so hover showed
   it beside the outer type. That no longer happens. No action needed.

7. **info: benchmark visit counts drop.** Fewer `Budget::nesting` calls
   means a smaller `total_visits` on nested-`cases` benchmarks. If SW-6814's
   performance-log entry (D3444) doesn't say so, it should, so the drop
   isn't read as a regression or a gain elsewhere.

## Not checked

- No builds, tests or probes were run. That notes and terms are the same
  is argued from the code, not measured.
- `node`'s own work and the case-tree compiler weren't reviewed beyond the
  diff; they are unchanged.
- The stack figures (3.6 KiB a level, a 210 KiB peak) weren't measured
  again.
