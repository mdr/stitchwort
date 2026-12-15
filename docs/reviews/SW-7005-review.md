# SW-7005, SW-7004 review: `cases then t` pre-checks `t`'s auto obligations

Reviewer: Opus paper lane, 15 Dec 2026. Diff: `main...lane/SW-7005`
(commit 9d409c8cd and two board commits). Read only; no builds or tests.

**Verdict: merge.** One follow-up worth filing (finding 2a), and two
optional wording fixes. Nothing blocking.

## What changed

- `Elaborator::failing_obligation(from)` (crates/elab/src/auto.rs:320)
  runs `prove` on each obligation queued since `from`, skipping interface
  goals (:330), placeholders already solved, and goals with an unsolved
  metavariable (:344), inside an `undo::Snapshot` that is always restored
  (:347).
- `by_body` (crates/elab/src/cases.rs:990) calls it after `t` checks; a
  failure fails the attempt, which is then undone as any failed `t` is, so
  the node goes on to `by_parts`, `substitute`, `apply_guarded` and the
  splits (`node_closers`, cases.rs:799).
- On a failed attempt `by_body` truncates `lambda_warnings` to the length
  before the attempt (cases.rs:1010), as `goals.rs`'s lemma trial already
  does (goals.rs:2528).

## 1. Soundness: can the pre-check leak state?

No leak that matters.

- **Metas, obligations, queue, drafts, defaulted literals, goals, steps,
  lint facts, probe state, local context:** all in `Snapshot`
  (`undo.rs`, `Attempt::mark`/`restore`). `prove`'s interface sub-goals
  go through `implicit_arg`, which queues new obligations; those are cut
  by the restored obligation length.
- **`Decl` memos** (`wanted_equation`, `auto_equation`,
  `auto_equation_failed`, `equation_wanted`, `taken_proofs`, the SW-6988
  counters): written by `matching.rs` while *checking* expressions, not by
  the proof search. `prove` only reads `auto_equation_failed`, for a
  message's note (auto.rs:423). The pre-check runs after `check` returned,
  so no `match` is open and `taken_proofs` is at its outer length, the
  same as at the end of the declaration.
- **Unrestored `Attempt` fields:** `rigid_divergence` can only add a
  second check of a body that failed anyway (its field doc);
  `instance_steps` is for interface trees, which are skipped; the guarded
  fields (`call_memo`, `pending`, `waiting`, ...) are put back by their
  guards.
- **Session caches** (`caches.decision_order`, `result_heads`) memoise
  context-free facts; harmless.
- **Cache reads:** `reads::note` is not undone by `Snapshot`, so the
  definitions the pre-check unfolds stay recorded. That is over-recording,
  which is the safe side: whether the case splits now depends on those
  definitions, and they are in the key.

The kernel checks the final term in any case; nothing here can put an
unproved obligation into it (a failed pre-check fails `t`'s attempt, and a
passed one leaves the obligation for the end, as before).

## 2. Term changes: is "no hash changed" by construction?

Mostly. If the pre-check agrees with the end-of-declaration search, the
outcome is unchanged: success keeps `t` exactly as before (the snapshot
undoes the trial proof), and failure means the declaration failed before,
so it had no hash. A hash can change, or a passing proof start failing,
only where the pre-check fails and the end search would succeed. The goal
is fixed (no metas), the context is the obligation's own, and `prove` is
the same function. The differences that remain:

**(a) Metas in the context, not the goal (follow-up, low risk).**
`has_meta` checks only the goal. A hypothesis whose type still has an
unknown, solved later in the declaration (a queued check resumed by
`resume_from(0)` in `solve_obligations_until_stuck`, auto.rs:146, or a
literal defaulted at the end, queue.rs:1819), may be what proves the goal
at the end but not at the pre-check. `prove`'s first step unifies each
hypothesis type with the goal, which usually *passes* the pre-check by
solving the unknown (then undone), so the gap is in the later steps
(`from_facts`, `decide`, arithmetic) reading such a hypothesis. I couldn't
construct a case: inside `cases then t` the binders are usually pattern
variables of known type. The conservative fix is one more skip: also skip
an obligation if any of `ob.types` has an unsolved metavariable (cheap
compared with `prove`; a type too large to read back already counts as
having one). Suggest filing it as a small ticket rather than holding the
merge.

**(b) The placeholder solved later by unification (theoretical).** The
end search skips an obligation whose metavariable unification has filled
since (auto.rs:192). The pre-check sees it unfilled and searches. If the
search fails and something after `by_body` returns would have filled the
meta with an explicit proof, a proof that checks today would now split.
After `check` returns for `t`, only resumed queued checks could do that,
and only if a type mentions the proof argument. No skip covers it;
covering it would need the queue resumed in the pre-check, not worth it
for a case I can't build.

**(c) Ordering between obligations.** A meta-free goal can't depend on
another obligation's solution, except through a context type mentioning
that proof: covered by (a)'s skip.

**(d) Interface goals and literal defaulting.** Interface goals are
skipped; a goal whose literal type is still unknown contains that meta and
is skipped by `has_meta`.

**(e) Step budget.** The pre-check's steps aren't refunded (`undo.rs`
module doc). A declaration within about 2x of its budget in `[auto]`
searches under `cases then` could now run out. See 3.

So: by construction for meta-free contexts, with (a) and (b) as residual,
rare gaps. The lane's evidence (the hash-stability and example snapshots
unchanged) fits. Overmind's rolling whole-AoC and roguelike checks are the
place this would show if it happens.

**Wording (optional):** `failing_obligation`'s doc (auto.rs:311-318) says
the end search "would run on the same goal and fail the same way". True of
the goal, not quite of the context (2a, 2b). Suggest "would, with the
context as it is, fail the same way".

## 3. Cost

A `t` that closes a case now has each of its non-interface, meta-free
obligations proved twice: once in the pre-check, once at the end. With
`cases then t` nested *d* deep inside `t`, an obligation queued at the
innermost level is pre-checked once per enclosing level, so *d* + 2
searches: linear in depth, not exponential. Each level's pre-check only
runs after that level's `check` succeeded, and is undone, so it doesn't
multiply the split tree. The split tree grows only where a `t` that
"succeeded" before now fails, and those declarations failed before. The
outer retry loops (body attempts, `holes_by_arguments`) multiply the
pre-check as they already multiply `check`. Risk is the budget point in
2e, not blow-up.

## 4. The changed example's warning

It was stray. The removed snapshot's note says `in the goal
`pick b ≤ pick b``: `b` unsplit, so it came from the root, where the
example's own comment says `t` fails (the `Succ _` arm). On `main` that
attempt was undone but its `W-MATCH-NOT-FOUND` kept, since that code is
not in `UNDONE_WARNINGS` (state/attempt.rs:199). The leaves, which keep
`t`, don't warn. The warning goes because of SW-7004's truncation, not
SW-7005's pre-check (the root failed before too).

On SW-7004's design: truncating every warning, not just
`UNDONE_WARNINGS`, also drops warnings that are true of the code whatever
the attempt (`W-LAMBDA-SHADOW`). They come back wherever `t` is checked
again and kept, so they are lost only where every case closes without
`t`, where `t` did nothing. Acceptable, and the same choice as goals.rs:2528
and the body-retry loop (lib.rs:4044).

## 5. Scope

Accepting more: a `cases then t` whose `t` "succeeded" at a node with an
obligation unprovable there failed at the end before; now the node splits
or closes another way. Accepting less: only through 2a, 2b and 2e, none
of which I could build. No proved tool or acceptance theorem is touched,
and the change narrows nothing on purpose; no D question needed.

## Tests

The two new examples cover the fix (`cases-then-auto-sees-split.sw`
fails on `main` with E-AUTO-STUCK, per the ticket) and the warning
(`cases-then-rolled-back-no-warning.sw`), each with a hash snapshot. The
docs line from SW-7001 (docs/syntax.md, `cases` "When it fails") already
says a failing `[auto]` argument is rolled back; optionally it could cite
`cases-then-auto-sees-split.sw` for "fails before the split, closes after".
