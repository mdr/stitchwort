# SW-7022 review: kept rewrite motives, and SW-7024's gating

Opus paper review of `lane/SW-7022`, commit 06098b994, 15 Dec 2026. Code
read only, no probe run. Context: `docs/reviews/SW-7018-review.md`.

**Verdict: merge with one small fix** (SW-7024's gate, §3), optional
otherwise. I found no narrowing in the kept-motive change itself.

## 1. Narrowing (D3688)

The check made of a kept motive is `check_motive`'s own check of a
meta-free motive, which SW-7018's review already found no stricter than
the kernel's check of the `J`. So the question is only whether a kept
motive can be checked when its `J` never reaches the kernel, or in
another context.

- **Context and level.** `KeptMotive.saved` is `cx.save()` taken in
  `replace_occurrences_carrying` (rewrite.rs:2186), the same `cx` the
  step's `J` is built in, and `check_kept_motives` (rewrite.rs:3493)
  rebuilds it with `saved.ctx(self)`. The motive and sides are the
  step's own (`motive.clone()` is the term the `Step` carries).
  `settled_motive` (rewrite.rs:3525) quotes the context's types at the
  whole context's level, as `kernel_context` does, so the case-split
  read-back the lane hit is covered. A `J` inside a lifted helper lands
  in the closure-converted context, but that is the same situation as a
  meta-free motive checked at once today, not a new one.
- **Undone attempts.** The push happens only on the `Ok` path, after
  `round_trip` and the other checks, so a failed pass of the carrying
  loop (`replace_occurrences_as`) pushes nothing. Every undo I found goes
  through `Attempt::restore`, which truncates `kept_motives`: `Snapshot`
  (undo.rs:61, which `try`, `first`, the as-written `attempt`s,
  `hypothesis_as_written`, `under`, `repeatedly`'s per-rule loop and
  `refined_by_guard` use) holds an attempt mark, and the four raw
  `attempt.mark()` users (check.rs:2371, check.rs:6514, dot.rs:2041,
  reading.rs:2192) restore through it too. I checked the places that
  drop a `Replaced` without restoring: `replace_solving_instances`'s
  `solved` search runs with `by_instances`, which returns `step: None`
  before the push (rewrite.rs:2096), so it keeps nothing; the
  as-written `search_with` returns `Unchecked`/`Incomplete` without the
  step, but its caller `attempt` restores on every outcome but
  `Kept`/`Unconfirmed`; `repeatedly` restores when a found step makes no
  progress. No path found that discards a step with its motive kept.
- **Reused meta numbers.** Metas made inside an attempt and the motives
  pushed inside it are truncated together. Whole-store resets clear the
  list: `Attempt::reset` (per declaration, via `clear_metas`) and
  `rewind_globals` (lib.rs:2166), the one direct `store.clear_metas()`
  call.
- **Where the check runs early.** At lift.rs:1896 a group of helpers is
  admitted; a motive is checked there only if it mentions no unknown and
  no `Pending` definition. A failure there inside an alternative makes
  that alternative fail and the next be tried, where before the
  declaration failed in the kernel: wider, not narrower.

Residual risk, not found but not ruled out by reading: an elaboration
whose term is thrown away without an attempt restore (one that also
keeps its goals and lint facts). The undo module's rule is that every
alternative goes through `Snapshot`, and I found no exception.

## 2. Missed checks (not blockers)

- `finish` (lib.rs:2197-2198) clears what is still unsettled. `finish`
  runs at the end of each declaration part, including each parameter's
  type (lib.rs:3303, 3320, 3527) and `defaults.rs:276`; a motive kept
  before such a part whose unknown is solved only after it is dropped
  and reaches the kernel's bare message, as before.
- If `check_kept_motives` returns `E-REWRITE-MOTIVE` and a caller catches
  it (an alternative), the list was `mem::take`n and is not put back, so
  the motives kept before that attempt's mark are lost (the restore's
  truncate is then a no-op). Only missed checks. Putting `unsettled` and
  the rest back before returning would fix it.
- Helpers admitted with an unknown still unsolved in a kept motive go to
  the kernel unchecked, as before.

## 3. SW-7024 gating

`has_decision(cx, equation, shape, false)` (rewrite.rs:1844) is false
either when the carrier isn't `Bool` or when no subterm of the searched
term is a decision (`carry.met`). The second is exact: the carrying
search fires only on a `carry.met` subterm of the same term with the
same `Carry::new` (`Search::carried`, via `carried_equation` with
`calls = false`), so with none, the `WhereOther` and `Everywhere` passes
are the `(No, false, Some(false))` pass again, with the same budget, and
fail as it did.

The first is not quite: `is_bool` forces the carrier, and an unsolved
meta carrier (a rule whose type is still open) is "not `Bool`". The old
proofs passes ran with the carry active anyway, and `Search::decide`
unifying a decision's `Bool` test with the left side could solve the
carrier to `Bool` and carry there. So in that corner SW-7024 can turn an
accepted `rewrite` into a refused one. It was already the gate of the
first passes (`projections`), so the corner is old for those, but for
the proofs passes it is new.

**Fix:** gate the two proofs passes on the decision search alone, not
the carrier: a helper like `has_decision` without the `is_bool` test (or
`decided || carrier is an unsolved meta`). Then the skip is exactly the
cases where the carry can't fire, and the change is result-preserving.

## 4. Cost

With nothing kept: `check_kept_motives` is a `RefCell` borrow, a
`mem::take` of an empty `Vec` and an empty `extend`, at `finish` and at
each lifted group; the attempt mark gains one `usize`. Negligible.

With motives kept: `cx.save()` clones the context's vectors once per
kept motive, and `settled_motive` zonks the motive and reads back every
context type each time the list is checked (every lifted group, and
`finish`), so `groups × kept × context` in the worst case. Fine for
today's rare kept motives; worth caching "settled" if a profile ever
shows it.

## Not checked

The example and snapshot read as right but weren't run; no probe of the
meta-carrier corner in §3.
