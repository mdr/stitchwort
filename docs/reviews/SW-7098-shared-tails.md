# SW-7098 review: shared tails in branch equations

Opus code review, 16 Dec 2026, of `lane/SW-7098` (`dc03d3065`, board commits
aside) against `main`: `crates/elab/src/equations.rs`,
`crates/elab/src/equations/induct.rs`, `crates/driver/tests/resources.rs`,
20 hash snapshots, `docs/performance/log.md`. Paper review: no builds or
tests, only the two existing release binaries on probe files.

**Verdict: merge.** No blocking findings. Statements and the set of
generated equations are unchanged on every probe; only proofs of equations
with two or more adjacent `if`/`if h:` steps change, and the snapshot churn
is exactly those. Two nits.

## 1. Statements unchanged, no new refusals

`steps_proof` only builds `q`; the statement is still `lhs = run.cur` over
`run.binders` (equations.rs:3952, 3996), so the statement can't change by
construction. `then`'s `matches!(q, Term::Refl)` test is unaffected: `q` was
never `Refl` with a non-empty `steps`, and `s > 0` needs two steps.

Checked on probes with both binaries: for each definition, `stitchwort doc
NAME FILE` (the list of generated and not-generated equations, with reasons)
is byte-identical, and `dev term FILE EQ --type` gives the same type for
every equation; for the recursive ones `dev term FILE NAME.induct --type`
(type and value) is identical. 88 equations over 21 definitions:

- plain `if … else if …` chains (Nat tests, `&&`/`||`/`not` conditions);
- `if h:` chains whose `then` branches use `h` (`needs n h`), Dec→Dec,
  Ite→Dec and Dec→Ite links, an `if h: b = True` (the D2186 `normal` else);
- an `if h:` whose taken branch uses `h` and holds a further chain (the
  `let`'s lambda keeps `h`; the inner steps name the statement's `h`, as the
  old proof did, closed by proof irrelevance);
- mixed `if`/`match` (on the arm's variable and on an expression,
  `match found: xs.head`), an `Option` `<-` then a chain, nested `if`s in
  conditions, `let`s and a local `def` before and between steps,
  function-valued branches, a dependent result type (`Box (n + 1)`, so the
  `let`'s type `Unit → Box (n + 1)` mentions the binder);
- structural recursion, `decreasing` with recursive calls under a test's
  `else` (hypotheses from the plain-if decrease proofs), overlapping arms
  with chains in each.

The `let` types are right: `params[chosen].ty` from the head's declared
type, instantiated innermost-first with `args[k]` shifted from `depth` to
`to + k` (equations.rs ~2100), which matches `Term::instantiate`'s
convention (the value at the outer depth). For `Bool.ifThenElse` that is
`Unit → a`, for `Decidable.elim` `p → a` or `¬p → a`. The kernel checks the
`let`'s value against it, so a wrong type couldn't be silently accepted, and
every probe's equations were admitted.

The new `skip`s in `shared_branch` (head not a `Def`, too few parameters,
branch not a lambda) are unreachable: `branch_steps` has already required
the head to be `lib.ite`/`lib.elim` and `args[chosen]` to be a lambda
(`lambda_body`, equations.rs ~4150). No valid program loses an equation.

Pre-existing, the same on `main` (not this change; worth a ticket):
`if h: b = True then 0 else if n == needsNot b h 1 then 1 else …`, an
`else` of a D2186-normalised condition whose refutation the rest uses
inertly (a proof argument): its three `else` equations are "Not generated:
the kernel refused the generated proof (E-TYPE-MISMATCH)". The statement's
binder is `b = False` but the rest mentions it where `¬(b = True)` is
needed; the `marked` path remaps this (`refutation_of_other`), the equation
path doesn't. Probe: `c2` in the scratch file below.

## 2. de Bruijn handling

- `steps_proof` puts the `s` lets innermost, at levels `top..top+s`, so
  every step is built at `at = top + s` and `z` shifted by `s`: hypotheses
  (`Var(at - 1 - depth)`), `uniq`, `normal`, a helper's `proof` and `hyp`
  all reach `at` by the same `up`/`shift` as before. ✓
- Step `shared[j]`'s variable is `Var(j)` at `at`: its `let` is at position
  `p = s - 1 - j` from the outside, depth `top + p`, so index
  `at - 1 - (top + p) = j`. ✓ It is already at `at`, so `with_tail` rightly
  doesn't shift it (the "doesn't shift the branch it replaces" comment is
  accurate; ite_step's own `shift(by)` of every argument moves it with the
  rest, `Var(j + 2)` under the motive's two binders). ✓
- Linked values: the next step's `let` is at position `p - 1`, `Var(0)` at
  `to`, `Var(1)` under the branch's lambda (`call_with_tail`). Its
  arguments, at `depth + 1` with level `depth` the step's hypothesis, are
  shifted by `to - depth` above index 0, so level `depth` becomes the
  lambda's variable and the rest keep their levels. For an `if`, the branch
  doesn't mention it (`branch_steps` skips otherwise); for `if h:`, the
  lambda's variable has the branch's own type, so the value is the original
  branch body with its sub-branch abstracted, better typed than the
  statement in the normal-else case above.
- Unlinked values (a shared step whose next shared step isn't adjacent, as
  around a helper step) are the branch body shifted by `to - depth` above
  index 0: the whole branch, as before. ✓
- The h-using branch (`uniq: Some`) stays written out: `chosen` returns
  `None`, so it is neither shared nor replaced; `dec_step`'s `remap` from
  `top + 1` works at whatever `top` it's given. Its inner steps' `q` names
  their tails by variable, which the kernel unfolds against the written-out
  branch in the `J` motive. Since `proof_is_inert_in` now settles nearly
  every branch (a probe whose branch uses `h` as a proof argument got
  `uniq: None` and was shared), this path is rare.
- `PerLeaf` proofs go through `remap` and `refine`, which handle `Let`
  (equations.rs ~6217) and leave the internal binders alone. ✓
- docs/core.md: a `Let` may not have a `Case` under it; the `q` chain has
  none (`ite_step`, `dec_step` and helper steps build `J`s and applications
  of equation constants). ✓

## 3. Snapshots and the test

All 61 changed hash lines are equations named with two or more
`.ifTrue`/`.ifFalse` segments (checked by script over the diff); no
one-`if` equation, prelude hash or other declaration moved. Three snapshots
(greater-than, if-decidable, multiline-if) also change their insta header,
`expression: "lines(session, d, f)"` → `expression: lines`, from being
re-recorded; 467 snapshots still have the old header, harmless.

`a_long_if_chain_has_equations_quadratic_in_it` (resources.rs:763) is
meaningful: it loads a 200-deep chain and uses
`f.eq.ifFalse×6.ifTrue 7 byComputing×7` to get `f 7 = 7`, so it checks the
statement's shape too, and bounds the kernel work at 100M against about 33M
now and an extrapolated 800M+ before (the log measured >120 s on `main`, so
the test fails there either by the bound or by timing out).

## 4. induct.rs

`unmark_step` carries `yes` through; the other match (induct.rs:1598) uses
`..`. Functional induction doesn't call `step_proof`/`steps_proof`; its
statements and proofs are byte-identical on the recursive probes
(`c3`, `c4`, `c8`). ✓

## Nits

1. **resources.rs:763, depth.** The test checks a 6.75 s program (the log's
   depth-200 figure). Depth 100 separates the two just as well (8.2M steps
   now against 105M before, bound say 30M) at about a quarter of the time.
2. **equations.rs:2092 and the three `skip`s in `shared_branch`.** The
   `unreachable!` panics in the elaborator if `shared` ever picks a helper
   step, and the `skip`s would drop the equation outright. All are
   unreachable today; returning `None` from a fallible "share this one"
   and falling back to the written-out branch would make them robust
   without a refusal path. Optional.

## Probes

`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/r7098/`
(`a.sw`, `b.sw`, `c.sw`, `d.sw`, and `cmp.sh FILE DEF…`, which diffs
`doc`, each equation's type and `.induct` between the two binaries).
