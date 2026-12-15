# SW-1886 review: core limits fail, never choose

Reviewer: Opus, 15 Dec 2026. Diff: `main...lane/SW-1886` (ebd7d7f5d).
Code read only; no probes run.

**Verdict: merge with small fixes** (F1, F2 below; F3-F5 optional or
follow-up tickets). Nothing for Matt: the change refuses only where the
answer used to depend on the build, the clock or a budget, never a
program whose result is the same in every build.

## 1. Soundness and trust

- `proof_params` (crates/core/src/check.rs:4065) is strictly stricter. The
  old path returned `Rc::from([])`, which `DataInfo::is_proof_param`
  (globals.rs:685) reads as "no parameter is a proof", so comparison
  skipped *fewer* arguments (value.rs:7161). Fewer proof-irrelevant
  comparisons means fewer conversions succeed: weaker, not unsound. The
  real defect was non-determinism: the marks are not hashed and not
  stored in the check cache (recomputed on both the declare and the
  trusted-admission path), so a group could get different marks cold
  and cached, or by limit, and a later definition could check on one
  path and fail on the other. Worth noting as a determinism fix, not a
  soundness fix.
- Both callers of `push_data_group` (check.rs:4010, 4654) propagate with
  `?`/return; no `unwrap`/`expect` added. The error is the ordinary
  `E-RESOURCE` from `eval`/`sort_of`.
- Error ordering: `proof_params` now runs first in `push_data_group`,
  before anything is pushed to the environment, so failing leaves no
  half-installed group. Good.

## 2. Narrowing / behaviour change

- D3688 doesn't apply (no proved tool's acceptance changes). The
  question is whether a program that checks today now fails.
- **Deadline in an `attempt`.** The deadline (wall clock or the
  deterministic `work_cap`) is absolute and not reset by `restore`, so
  before this change the outer operation hit the same deadline within
  `POLL` steps of the skipped equation. A declaration could only survive
  if it finished in fewer than `POLL` further steps, i.e. by timing luck.
  Turning that into an error removes a clock-dependent result; no
  realistic program loses.
- **Out of stack in an `attempt`.** `start_attempt` keeps the
  operation's stack floor, so reaching it means the operation itself is
  at its stack limit; `Budget::attempt`'s drop already passes this on
  (budget.rs:683) for every other attempt in the code base. Before, the
  equation was skipped quietly (recorded in `equation_skips`, shown in
  docs) and the definition kept checking. A program could hit this in a
  release build today and now fail, but the same program already gave a
  different elaborated result in a debug build (SW-962). Acceptable, and
  consistent with D2543 ("limits fail, never choose"). The verifier
  should run the hash snapshots and the `function_induct` proofs tests,
  and Overmind's rolling AoC check covers the rest.
- Step, size and frame exhaustion in an attempt still skip the equation
  (the attempt's own, build-independent budget): unchanged, as intended.

## 3. `Budget::restore_attempt` (budget.rs:921)

Ordering is right: read the attempt's `exhausted` and `out_of_stack`
before `restore`, restore, then set and `arm()`. No double reporting: the
outer `exhausted` is set only if it was `None`, and `equations.rs`'s
`attempt` then returns the fatal error unchanged (the `Skip` guard needs
`exhausted().is_none()`), which the callers at equations.rs:2652, 2661
and 2764 return. Cancellation is handled by `restore` already.

- **F1 (fix).** `self.out_of_stack.set(out_of_stack)` (budget.rs:935)
  *clears* the outer operation's flag when the attempt ran into the
  deadline (attempt's `out_of_stack` false) but the outer had been out
  of stack before the attempt began. `Operation::drop` only ever sets it
  to `true`. Write `if out_of_stack { self.out_of_stack.set(true); }`.
- **F2 (fix, doc).** The doc says "as dropping an [`Budget::attempt`]
  does", but `Operation::drop` passes on only out-of-stack, not the
  deadline. Either say it also passes the deadline on, unlike the drop,
  or (better, follow-up F5) make the drop do the same so the two agree.
- Stale docs left behind: the `proof_params` field doc at
  crates/core/src/globals.rs:570 still says "empty if that ran out of
  budget"; and `Elaborator::attempt`'s doc (equations.rs:2780) should
  say that running out of stack or time stops the declaration. Fold
  these into F2.

## 4. Tests (crates/core/tests/it/trusted.rs)

- `running_out_of_steps_on_proof_params_fails_the_admission`: tests the
  right thing (admission with `work: 1` is `E-RESOURCE`; with the default
  limits it records `[true]`). Nothing after `push_data_group` in
  `admit_trusted_data_decls` steps, so it should fail before the fix,
  but the lane report doesn't show that (CLAUDE.md: show it failing
  without the fix). **F3:** the first admission's `start(..)` result is
  bound to `_operation` and never restored: `Saved` is not a guard, so
  that operation leaks for the rest of the test. Use
  `budget.operation(Limits::default())` (a guard) or restore it.
- `restore_attempt_passes_a_deadline_on`: fine as a unit test of the
  deadline branch. **F4 (optional):** it doesn't cover the `false` return
  (steps exhausted, not passed on) or the F1 case (outer already out of
  stack); a three-line case for the former would pin that step
  exhaustion still lets `equations.rs` skip.

## Follow-ups worth filing

- **F5.** `Operation::drop` for `Budget::attempt` (budget.rs:683) passes
  on out-of-stack but not the deadline, so every other attempt in core
  (conversion "no"s, `aside`) can still turn a passed deadline into a
  "no" for up to `POLL` steps. Pass the deadline on there too, and have
  `restore_attempt` share one helper with the drop.
