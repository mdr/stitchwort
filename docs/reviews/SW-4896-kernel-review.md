# SW-4896: review of the kernel's `byComputing` fallback

Reviewed: `git diff main...lane/SW-4896` at `28a5272bd` (code commit
`fc3927c1d`), 29 Nov 2026. The code was read; nothing was built or run.
Line numbers are the lane's.

**Verdict: merge.** No required changes; three optional follow-ups at the end.

## The change

`admit_group` checks a body that is `Refl` alone against its type evaluated
strictly (gluing off, the SW-3930 shortcut, `4dc957700`). That evaluation
now runs inside `Budget::unless_out_of_frames` (`budget.rs:785`). If it
runs out of frames, the check carries on with `def_type` and gluing on
(`check.rs:2888-2909`), which is the route every other body takes and the
one a `Refl` body took before SW-3930 (`58844abe0`).

## 1. Can the fallback accept something false, or something the kernel would refuse with unlimited resources? Sound

The fallback adds no new way of deciding. After it, the code is the
non-`Refl` path exactly: `glue` set to true, `def_type(g, def)`, then
`check` with gluing on, under the same transparency guard (`_set`,
`check.rs:2860`). So the only question is what the aborted attempt leaves
behind. I went through every piece of state the evaluator can write:

- **The machine's stack** is a local of `run_on` (`value.rs:2028`), dropped
  when the error returns. Nothing pending survives.
- **Call unfoldings** are written only when a forcing finishes
  (`Frame::Unfolded`, `value.rs:2712`); an aborted forcing writes nothing.
  One that did finish inside the attempt is a correct value, and is tagged
  with the modes it was made in: `Kept::fits` (`value.rs:334`) refuses an
  unfolding made with gluing off to a reader with gluing on, so the glued
  route recomputes it. With gluing off the attempt makes no calls of its
  own.
- **Rule K and S answers** (`Machine::cast_answers`) are cleared by a drop
  guard when the outermost test ends, on an error too (`value.rs:634`).
  `Machine::reached` is restored the same way (`value.rs:593`).
- **The conversion tree memo** (`TREE_MEMO`) records only finished
  answers, and is emptied by `TreeMemo`'s drop when the outermost
  comparison closes, on an error too (`value.rs:7138`).
- **`ASKED` / `FORCED`** are reset at the start of every read
  (`start_read`, `value.rs:4336`).
- **Metavariables**: the kernel has none (epoch 0). `apart_sets` only grows.
- **`glue`** is set before `def_type` and put back to `was` after
  (`check.rs:2897`, `2909`).
- **Budget**: `exhausted` and `out_of_stack` are the attempt's own and are
  restored by `Operation::drop` (`budget.rs:640`); `ran_out_in` and
  `deepest` are put back (`budget.rs:814`). Left changed: `peak_frames`,
  `entered` and `entered_user`, which feed messages and the timings report
  only.

None of this is new exposure: an `E-RESOURCE` in one declaration has
always been followed by checks of later ones with the same machine. With
unlimited resources the strict route finishes and the fallback never runs,
so that half of the question rests on SW-3930's invariant (both routes
evaluate one checked term), which this change doesn't touch.

## 2. Is the frames/other distinction exact? Sound

`frames_only` is `Err(Depth)` with `out_of_stack` unset
(`budget.rs:800`). `Depth` has two sources in `crates/core`:
`too_much_pending` (`budget.rs:1448`: the frame limit, or the cap of
200,000 pending segments, `value.rs:2184`), and `run_out` for the stack
floor, which sets `out_of_stack` (`budget.rs:1473`).

- **Stack**: `run_out` gives `Depth` with the flag set, and `nesting` gives
  `Nesting` with it set (`budget.rs:1292`). Neither is `frames_only`, and
  `Operation::drop` copies the error to the outer operation.
- **Deadline**: `Err(Deadline)`, with `out_of_stack` set by
  `deadline_passed` (`budget.rs:1067`), so it ends the operation.
- **Cancellation**: `Err(Cancelled)`; `restore` re-asserts it
  (`budget.rs:955`).
- **Steps, size**: the `Err(e)` arm copies the attempt's error to the
  operation and zeroes `work_limit` (`budget.rs:820-827`).

The first error is the one returned (every later one reads `exhausted`),
so a stack or deadline error can't hide behind a later frames error. Inner
attempts pass stack and deadline up through the same drop; the only
`start`/`operation` calls that would swallow the flag are in test modules.
"Out of frames" includes the pending-segment cap; both are counts, the same
in every build.

## 3. Step accounting. Sound

- The attempt's limit is `limit - work` (`budget.rs:789`), so it fails for
  steps at the same total a direct run would.
- `spent` is read before the guard drops; `restore` adds it to
  `finished_work`, and lines 806-808 move it back to `work`. `total_work`
  is unchanged and the operation's count is `W + S`.
- After a fallback the glued route runs under the original limit with
  `W + S` already used. One limit per theorem, never two.
- Double counting: a theorem needing `G` steps glued is refused for steps
  if `S + G` is over the limit. On `main` it was refused for frames, so
  nothing accepted before is refused now. `S` is the cost of reaching the
  frame limit, a few million steps against 10 billion, unless the strict
  route does long shallow work first.

## 4. Determinism. Sound

The fallback is taken on a count of frames or segments, never on stack
position or time; stack, deadline and cancellation end the check with no
answer, as `Budget::attempt`'s doc requires. A build that reaches its stack
floor in the strict attempt before the frame limit reports `E-RESOURCE`
where one with smaller Rust frames falls back and may accept: "no answer"
against an answer, as the stack limit already allows everywhere, never two
answers. Step totals on the fallback now depend on `Limits::frames`, which
is one of the limits.

## 5. Does `docs/core.md` say what the code does? Yes

Line 293 states the attempt, the trigger, the fallback route, the step
charging and that other errors end the check; all match. Nits, not
required: "runs out of frames" also covers the pending-segment cap, and
line 292's bracket still says only "whose type is evaluated unglued".

## 6. Tests and examples

- `a_refl_body_too_deep_to_compute_strictly_is_checked_glued`
  (`kernel.rs:1940`): `deep` and `wrong` do go through the fallback (3,000
  levels against 1,000 frames), and `wrong` shows a false statement is
  still `E-REFL` there. **`costly` shows less than its comment says**: with
  2,000 steps either route fails, so it would pass even if the fallback
  had a fresh step limit. The budget unit test
  (`budget.rs:1615`) is what covers the charging.
- `examples/accept/by-computing-deep-count.sw`: tests the fallback only
  while strict `count 2000000` needs more than the default 2,000,000
  frames (`budget.rs:417`). It does today (the ticket's repro), but the
  margin may be a frame or two; if strict evaluation ever needs fewer, the
  example passes without the fallback and says nothing.
- `examples/reject/resource-steps-unfolding.sw`, `check_early.rs` `SLOW`,
  the proving guide: `count 3000000` is now accepted, so they moved to
  `isEven 3000000`, which needs a frame per level on both routes. They
  still test what they claim, and now also that the fallback can run out.

## Optional follow-ups

1. A kernel test with a step limit between `G` and `S + G`, expecting
   `E-RESOURCE`, so the charging is tested where it matters.
2. A budget test that a stack or deadline error inside
   `unless_out_of_frames` ends the operation.
3. More margin in the accept example (`count 3000000`), or a comment
   saying the kernel test is the one that pins the fallback.
